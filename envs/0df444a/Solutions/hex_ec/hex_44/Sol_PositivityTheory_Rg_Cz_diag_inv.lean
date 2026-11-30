-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.diag_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:51:23.754392+00:00
-- url     : https://prove2.me/submissions/02d9e32e-446e-4af6-a8ac-496d70cdcbac

import Definitions.hex_f5.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_ContinuousInfGL
import Definitions.hex_14.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerLawUpperTriangularUnipotentAdelic
import Definitions.hex_1b.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_ConjSingleApply
import Theorems.hex_f3.hex_45.Thm_PositivityTheory_Rg_Cz_inv_upper

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
omit [NumberField E] [IsTotallyComplex E]
namespace PositivityTheory.Rg.Cz
theorem _root_.solution (b : GL (Fin a) (Cinf E)) (hb : ∀ i j : Fin a, j < i → b.val i j = 0) (i : Fin a) :
    b.val i i * (b⁻¹).val i i = 1 := by
  have h := congrFun (congrFun (Units.mul_inv b) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single i] at h
  · exact h
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h1 | h1
    · rw [hb i k h1, zero_mul]
    · rw [inv_upper b hb k i h1, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi
end PositivityTheory.Rg.Cz
