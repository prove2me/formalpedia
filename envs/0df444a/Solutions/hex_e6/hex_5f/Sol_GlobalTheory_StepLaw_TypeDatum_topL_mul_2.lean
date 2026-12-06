-- Prove2me | solution 2 for GlobalTheory.StepLaw.TypeDatum.topL_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:24:08.774593+00:00
-- url     : https://prove2.me/submissions/11170df2-f407-47ac-8071-81b32939dfad

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_4d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlacesLocalDatumBlockTriangularLaw
import Theorems.hex_2b.hex_14.Thm_GlobalTheory_StepLaw_TypeDatum_topL_apply
import Theorems.hex_05.hex_95.Thm_Formalism_L2_DIV_upper_block_val_submatrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StepLaw GlobalTheory.StepLaw.TypeDatum
variable {κ : Type} [CommRing κ] {a b r t j : ℕ}
namespace GlobalTheory.StepLaw.TypeDatum
theorem _root_.solution (hab : a ≤ b) {g : GL (Fin b) κ} (h2 : g ∈ blockTri (blk2 a)) {y : Matrix (Fin b) (Fin a) κ}
    (hy : LowZero a y) (s : Matrix (Fin a) (Fin a) κ) :
    topL a (g.val * y * s) = (upperLeftBlock hab g).val * topL a y * s := by
  ext p q
  rw [topL_apply hab, upper_block_val_submatrix hab h2, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine (Fintype.sum_of_injective (Fin.castLE hab) (Fin.castLE_injective hab) _ _ (fun m hm => ?_) fun m => ?_).symm
  · have hm' : ¬ m.val < a := fun h => hm ⟨⟨m.val, h⟩, by ext; rfl⟩
    rw [hy m l (not_lt.1 hm') l.2, mul_zero]
  · rw [topL_apply hab]; rfl
end GlobalTheory.StepLaw.TypeDatum
