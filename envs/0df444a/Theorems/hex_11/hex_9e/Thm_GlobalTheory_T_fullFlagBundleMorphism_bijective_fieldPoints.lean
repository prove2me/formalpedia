-- Prove2me | Theorems.hex_11.hex_9e.Thm_GlobalTheory_T_fullFlagBundleMorphism_bijective_fieldPoints
-- name    : GlobalTheory.T.fullFlagBundleMorphism_bijective_fieldPoints
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:04:52.938951+00:00
-- url     : https://prove2.me/theorems/119efbbd-9e1f-5aae-b84a-34ad9218847f
-- title:
--   T: full Flag Bundle Morphism bijective field Points
-- statement:
--   The T construction uses the full Flag Bundle Morphism bijective field Points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FullFlagBundleMorphismBijectiveFieldPointsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FullFlagBundleMorphismBijectiveFieldPointsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_0b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FullFlagBundleMorphismBijectiveFieldPoints
import Definitions.hex_e9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoBear
import Definitions.hex_b3.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FullFlagBundleMorphismBijectiveFieldPointsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fullFlagBundleMorphism_bijective_fieldPoints : ∀ (F : Type) [Field F] (ι : Type) [Fintype ι] (m : ι → ℕ) (X Y₁ Y₂ : Var F) (Eb : Fr (ratOf X) m 0) (S₁ : Fr (ratOf Y₁) m m) (φ₁ : X.Fn →ₐ[F] Y₁.Fn) (f₁ : Y₁.X ⟶ X.X) (S₂ : Fr (ratOf Y₂) m m) (φ₂ : X.Fn →ₐ[F] Y₂.Fn) (f₂ : Y₂.X ⟶ X.X), Reps Eb S₁ φ₁ f₁ → Reps Eb S₂ φ₂ f₂ → ∀ g : Y₁.X ⟶ Y₂.X, g ≫ f₂ = f₁ → (∀ (K : Type) [Field K] (p : Sp K ⟶ Y₁.X), CoBear Eb S₁ φ₁ S₂ φ₂ (p ≫ f₁) p (p ≫ g)) → ∀ (K : Type) [Field K], Function.Bijective (fun p : Sp K ⟶ Y₁.X => p ≫ g) := by sorry
