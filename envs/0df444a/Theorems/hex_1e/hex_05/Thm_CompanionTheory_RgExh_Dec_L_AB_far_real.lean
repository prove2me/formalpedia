-- Prove2me | Theorems.hex_1e.hex_05.Thm_CompanionTheory_RgExh_Dec_L_AB_far_real
-- name    : CompanionTheory.RgExh.Dec.L.AB.far_real
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:20:02.088933+00:00
-- url     : https://prove2.me/theorems/1e0589cd-9d9e-5e2c-9543-5c5648d3b4c8
-- title:
--   AB: far real
-- statement:
--   The AB construction uses the far real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/HilbertSchmidtNorms/AbsoluteL2OfLineChain.lean#L16-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/HilbertSchmidtNorms/AbsoluteL2OfLineChain.lean#L16-L59

import Definitions.hex_50.hex_6c.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_LineCurve
import Definitions.hex_47.hex_ce.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_AbsoluteL2OfLineChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ENNReal
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L CompanionTheory.RgExh.Dec.L.AB
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ → ℂ)} {m : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℂ} {ν : ∀ j, Measure (PSub ε (A j))} {τ : Fin m → S7.UJ ε → ℝ}
    {r : Fin m → ℝ} {Z : Fin m → Finset ℂ} {M c₁ R₀ C : ℝ}

theorem CompanionTheory.RgExh.Dec.L.AB.far_real (a b C c₁ s w c'' r t τy τx : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hlow : C⁻¹ * Real.exp (2 * t) * b ≤ a) (hup : a ≤ C * Real.exp (2 * t) * b)
    (hlog : c₁ * Real.log a ≤ τy) (hτ : τy = τx + t) (hτx : τx < 1) (hc₁ : 0 < c₁)
    (hs : s ≤ 0) (hw1 : s ≤ w) (hw2 : w ≤ s + 2 * c₁ * c'') (hc0 : 0 < c'') :
    a ^ w * Real.exp (2 * r * t) ≤ (C ^ (-s) * Real.exp (2 * c'')) * b ^ s * Real.exp (2 * (r + s + c'') * t) := by sorry
