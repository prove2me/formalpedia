-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.leadMinorE_lower_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:41:17.573456+00:00
-- url     : https://prove2.me/submissions/83ccc766-6694-4dad-b76c-ce373565b12f

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUpUniMulAlt
import Definitions.hex_09.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LeadMinorEMulUpper
import Theorems.hex_89.hex_13.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_sub_mul_lower
import Theorems.hex_d6.hex_46.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_det_lower_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution {N : ℕ} (A Z : Matrix (Fin N) (Fin N) E) (hA : IsLoUni A) (l : ℕ) :
    leadMinorE (A * Z) l = leadMinorE Z l := by
  unfold leadMinorE
  split_ifs with h
  · rw [sub_mul_lower h A Z (fun a c hac => (hA a c).1 hac), Matrix.det_mul,
      det_lower_one (A.submatrix (Fin.castLE h) (Fin.castLE h)) (fun a c hac => (hA _ _).1 hac)
        (fun a => (hA _ _).2 rfl), one_mul]
  · rfl
end PI.TermAttrConst.UnitaryGroupMassFormula
