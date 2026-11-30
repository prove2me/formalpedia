-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.sandwich_composite_on_H1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:44:38.114113+00:00
-- url     : https://prove2.me/submissions/de2a9719-f397-4e9b-bc77-b6672bdfe71f

import Definitions.hex_92.hex_ed.Def_Formalism_WachLatticeTwists_SandwichH1Classes_PerturbationForEveryTwist
import Definitions.hex_c1.hex_0e.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_SandwichCompositeOnH1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Polynomial
namespace Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
theorem _root_.solution : SandwichCompositeOnH1 := by
  intro ℓ _ G G' _ _ _ OC _ _ _ _ _ actO r S S' Y Y' h h' p hYY x
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ x
  show Submodule.mkQ _ _ = (ℓ : ℤ_[ℓ]) • Submodule.mkQ _ c
  rw [← map_smul]
  congr 1
  apply Subtype.ext
  funext g
  show (c.1 g ᵥ* Y') ᵥ* Y = (ℓ : ℤ_[ℓ]) • c.1 g
  rw [Matrix.vecMul_vecMul, hYY, Matrix.vecMul_smul, Matrix.vecMul_one]
  funext k
  simp [Algebra.smul_def]
end Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
