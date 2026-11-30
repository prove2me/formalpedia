-- Prove2me | solution 1 for GlobalTheory.T.section_extends_from_stalk_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:44:21.994581+00:00
-- url     : https://prove2.me/submissions/4a206404-b4b2-4df0-b1e9-83ab0da1b380

import Mathlib
import Definitions.hex_27.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionExtendsFromStalkPullback
import Mathlib
import Definitions.hex_df.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionExtendsFromStalkPullbackStatement
import Theorems.hex_8b.hex_aa.Thm_GlobalTheory_CompanionTheory_Ggeo_LocalLift_exists_open_extension


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X Y Z : Scheme.{0}} (π : Y ⟶ X) (p : X) (y₀ : Y), π y₀ = p → ∀ (c : Z ⟶ pullback π (X.fromSpecStalk p)) [IsClosedImmersion c] (s : Γ(Z, ⊤)), ∃ (W : Y.Opens) (f : Γ(Y, W)), y₀ ∈ W ∧ ((c ≫ pullback.fst π (X.fromSpecStalk p)).app W).hom f = Z.presheaf.map (homOfLE (le_top : (c ≫ pullback.fst π (X.fromSpecStalk p)) ⁻¹ᵁ W ≤ ⊤)).op s := by
  first | exact @GlobalTheory.CompanionTheory.Ggeo.LocalLift.exists_open_extension | exact GlobalTheory.CompanionTheory.Ggeo.LocalLift.exists_open_extension | (intros; apply GlobalTheory.CompanionTheory.Ggeo.LocalLift.exists_open_extension <;> assumption)
end _root_.GlobalTheory.T
