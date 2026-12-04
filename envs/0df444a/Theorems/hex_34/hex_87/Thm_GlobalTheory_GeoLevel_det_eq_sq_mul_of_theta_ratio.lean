-- Prove2me | Theorems.hex_34.hex_87.Thm_GlobalTheory_GeoLevel_det_eq_sq_mul_of_theta_ratio
-- name    : GlobalTheory.GeoLevel.det_eq_sq_mul_of_theta_ratio
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:07:06.700798+00:00
-- url     : https://prove2.me/theorems/3487fbf7-fde3-5d70-a862-c4ac76981929
-- title:
--   Geo Level: det eq sq mul of theta ratio
-- statement:
--   The Geo Level construction uses the det eq sq mul of theta ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSectionSqMultiplierAlongIsometryMove.lean#L38-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSectionSqMultiplierAlongIsometryMove.lean#L38-L82

import Mathlib
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceW0PowFourEven
import Definitions.hex_6d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AbsGeneratorRatioEqOneOfUnitFrameMove
import Definitions.hex_b6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaPointsChangeLevelIsometryLinearMap
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RatioSqEqDetJAut
import Definitions.hex_11.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChangeOfNormalisation
import Definitions.hex_61.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSecGeneratorFibre
import Definitions.hex_df.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaSqTransformLevelEight
import Definitions.hex_ab.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSectionSqMultiplierAlongIsometryMove
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.GeoLevel GlobalTheory.LevelCusp GlobalTheory.FrameUnif
open GlobalTheory.Dict (castFr)
open GlobalTheory.FrameNorm (IsUnitFr)
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.GeoLevel
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G.Key ReciprocityTheory.ChartRestriction.G.Key.Chi

theorem GlobalTheory.GeoLevel.det_eq_sq_mul_of_theta_ratio (E : Type) [Field E] [NumberField E] [IsCMField E]
    (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (D : Datum H) (g : ℕ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] D.La)
    (gam : D.La ≃ₗ[𝓞 E] D.La) (N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (P P' : D.La →+ (Fin g → ℂ))
    (h h' τ τ' : Matrix (Fin g) (Fin g) ℂ) (c₁ c₂ : Fin g → ℂ) (ρ : (Fin g → ℂ) → ℂ) (κ : ℂ)
    (hbas : ∀ a b, D.EF (bas a) (bas b) = -omegaStd a b) (hiso : ∀ a b, D.EF (gam a) (gam b) = D.EF a b)
    (hN : ∀ u v, N u v = bas.symm (gam (bas (Pi.single v 1))) u) (hP : ∀ a, P' a = P (gam a))
    (hn : ∀ k, h *ᵥ P (bas (Pi.single (Sum.inl k) 1)) = Pi.single k 1 ∧
      h *ᵥ P (bas (Pi.single (Sum.inr k) 1)) = τ *ᵥ Pi.single k 1)
    (hn' : ∀ k, h' *ᵥ P' (bas (Pi.single (Sum.inl k) 1)) = Pi.single k 1 ∧
      h' *ᵥ P' (bas (Pi.single (Sum.inr k) 1)) = τ' *ᵥ Pi.single k 1)
    (hτ : τ ∈ SiegelH (Fin g)) (hτ' : τ' ∈ SiegelH (Fin g)) (hu : IsUnit h.det)
    (h8 : ∀ i j, (8 : ℤ) ∣ N (Sum.inl i) (Sum.inr j) ∧ (8 : ℤ) ∣ N (Sum.inr i) (Sum.inl j))
    (hdet : (4 : ℤ) ∣ N.toBlocks₁₁.det - 1)
    (h₁ : ∀ k, c₁ k = 0 ∨ c₁ k = 1 / 2) (h₂ : ∀ k, c₂ k = 0 ∨ c₂ k = 1 / 2)
    (hρd : Differentiable ℂ ρ) (hρ0 : ∀ z, ρ z ≠ 0) (hρ1 : ρ 0 = 1) (hκ : κ ≠ 0)
    (hrel : ∀ z, thetaChar τ' c₁ c₂ (h' *ᵥ z) * ρ z = κ * thetaChar τ c₁ c₂ (h *ᵥ z)) :
    h.det = κ ^ 2 * h'.det := by sorry
