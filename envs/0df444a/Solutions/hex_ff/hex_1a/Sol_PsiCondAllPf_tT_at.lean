-- Prove2me | solution 1 for PsiCondAllPf.tT_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:59:22.562139+00:00
-- url     : https://prove2.me/submissions/d8036422-95d9-40b7-bcc4-97882cd27f3e

import Mathlib
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_d2.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_EmbeddingTraceSumAlt_NormUnitsOfCalculation
import Definitions.hex_67.hex_d0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PsiCondAll
import Theorems.hex_14.hex_13.Thm_PsiCondAllPf_tlin_eq
import Theorems.hex_8e.hex_4b.Thm_PI_ScPsiExists_UnitaryGroupMassFormula_tT_tmul
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct nonZeroDivisors
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Formalism.MainNotions.S
open PsiCondAllPf
variable (I : AutInst)
namespace PsiCondAllPf
theorem _root_.solution (t : I.E ⊗[I.F] Af I.F) (w : HeightOneSpectrum (𝓞 I.F)) :
    (PI.ScPsiExists.UnitaryGroupMassFormula.tT (PI.ScPsiExists.UnitaryGroupMassFormula.tau I.cm.fixed) t) w =
      Formalism.L2.SG.Pf.TypedLoc.trV I w (Formalism.UG.prV (E := I.E) w t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]; rfl
  | tmul e a =>
    have hp : Formalism.UG.prV (E := I.E) w (e ⊗ₜ[I.F] a) = e ⊗ₜ[I.F] (a w) := rfl
    rw [PI.ScPsiExists.UnitaryGroupMassFormula.tT_tmul, hp, Formalism.L2.SG.Pf.TypedLoc.trV_tmul, Formalism.UG.P.afsplit_mul_apply,
      FiniteAdeleRing.algebraMap_apply, tlin_eq, Algebra.smul_def]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, Formalism.UG.P.afsplit_add_apply, hx, hy]
end PsiCondAllPf
