-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.AdIndexEq.indexEq_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:35:19.903072+00:00
-- url     : https://prove2.me/submissions/c4daf722-1a2f-41fc-89a4-cf3ab01af782

import Definitions.hex_de.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_ModQOneOfClosure
import Definitions.hex_2c.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_ModQEqOneOfMemNormalizer
import Definitions.hex_e7.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_Assemble
import Theorems.hex_28.hex_79.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_mod_q_hom
import Theorems.hex_fc.hex_b6.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_locInert_of
import Theorems.hex_78.hex_99.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_locSplit_of
import Theorems.hex_73.hex_f4.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_modQ_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.AdIndexEq
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.MainNotions.S
namespace PI.UnitaryGroupMassFormula.AdIndexEq
theorem _root_.solution (hC : KComm) (hL : LiftU) (hJ : MatVInj) (hU : MatVU) (hK : KLocGlob)
    (hR : ReduceLoc) (hS : LocSplitChi) (hI : LocInertChi) : PI.AdIndexEq.IndexEq := by
  unfold PI.AdIndexEq.IndexEq
  intro I x
  have hM := mod_q_hom I.Gf (PI.AdIndexEq.Ksub I) (hC I)
  have hloc : ∀ v (y : I.Gf), SuppAt I v y → modQ (PI.AdIndexEq.Ksub I) y = 1 := by
    intro v y hy
    by_cases hv : IsFieldAt I v
    · exact locInert_of hC hL hJ hU hK hI I v hv y hy
    · exact locSplit_of hC hL hJ hU hK hS I v hv y hy
  have hxm := hR I x
  have hx : modQ (PI.AdIndexEq.Ksub I) x = 1 := by
    induction hxm using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨v, hv⟩ | hy
      · exact hloc v y hv
      · exact hM.2.1 y hy
    | one => exact modQ_one _
    | mul a b _ _ ha hb => rw [hM.1, ha, hb, one_mul]
    | inv a _ ha =>
      have h1 := hM.1 a a⁻¹
      rw [mul_inv_cancel, modQ_one, ha, one_mul] at h1
      exact h1.symm
  exact hM.2.2 x hx
end PI.UnitaryGroupMassFormula.AdIndexEq
