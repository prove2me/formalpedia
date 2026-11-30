-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.substitution_preserves_transvection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:18:13.829138+00:00
-- url     : https://prove2.me/submissions/0f0ac0b5-637d-478d-a07b-c169bed7bbd0

import Definitions.hex_83.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PropertySubmoduleWeightEntryComponent
import Definitions.hex_e2.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_SubstitutionPreservesOfGenerators
import Theorems.hex_3b.hex_e0.Thm_Formalism_MainNotions_G_GLWeightTheory_substitution_preserves_of_generators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {R : Type} [Field R] {ι : Type} [Fintype ι] (LL : Letters ι) {n : ℕ} (S : Set ι)
  {L : Type} [Field L] (φ : R →+* L) (W : Submodule R (MvPolynomial (ι × Fin n) R))
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (hT : TransvectionExpansion) (hW : ∀ a b k, a ≠ b → ∀ x ∈ W, divPow R LL S a b k x ∈ W)
    (a b : Fin n) (hab : a ≠ b) (t : L) :
    SubstitutionPreservesExtension LL S φ W (Matrix.transvection a b t) (Matrix.transvection a b (-t)) := by
  apply substitution_preserves_of_generators
  intro w hw
  rw [hT R L ι LL n S φ a b hab t w (w.totalDegree + 1) (Nat.lt_succ_self _)]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [← MvPolynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hW a b k hab w hw, rfl⟩)
end Formalism.MainNotions.G.GLWeightTheory
