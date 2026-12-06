-- Prove2me | solution 2 for GlobalTheory.T.eq_of_bear_common_fullFlag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:44:27.73904+00:00
-- url     : https://prove2.me/submissions/072adce1-d422-41cc-8142-5613c1e9c0f0

import Mathlib
import Definitions.hex_71.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfBearCommonFullFlag
import Definitions.hex_e9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoBear
import Definitions.hex_79.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfBearCommonFullFlagStatement
import Theorems.hex_34.hex_03.Thm_GlobalTheory_FlagBundle_eq_of_coBear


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] (ι : Type) [Fintype ι] (m : ι → ℕ) (X Y₁ Y₂ : Var F) (Eb : Fr (ratOf X) m 0) (S₁ : Fr (ratOf Y₁) m m) (φ₁ : X.Fn →ₐ[F] Y₁.Fn) (f₁ : Y₁.X ⟶ X.X) (S₂ : Fr (ratOf Y₂) m m) (φ₂ : X.Fn →ₐ[F] Y₂.Fn) (f₂ : Y₂.X ⟶ X.X), Reps Eb S₁ φ₁ f₁ → Reps Eb S₂ φ₂ f₂ → ∀ (K : Type) [Field K] (p p' : Sp K ⟶ Y₁.X) (q : Sp K ⟶ Y₂.X), p ≫ f₁ = q ≫ f₂ → p' ≫ f₁ = q ≫ f₂ → CoBear Eb S₁ φ₁ S₂ φ₂ (p ≫ f₁) p q → CoBear Eb S₁ φ₁ S₂ φ₂ (p' ≫ f₁) p' q → p = p' := by
  first | exact @GlobalTheory.FlagBundle.eq_of_coBear | exact GlobalTheory.FlagBundle.eq_of_coBear | (intros; apply GlobalTheory.FlagBundle.eq_of_coBear <;> assumption)
end _root_.GlobalTheory.T
