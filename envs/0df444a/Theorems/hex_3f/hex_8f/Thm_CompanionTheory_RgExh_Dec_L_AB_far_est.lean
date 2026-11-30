-- Prove2me | Theorems.hex_3f.hex_8f.Thm_CompanionTheory_RgExh_Dec_L_AB_far_est
-- name    : CompanionTheory.RgExh.Dec.L.AB.far_est
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:20:02.003183+00:00
-- url     : https://prove2.me/theorems/3f8f17ad-31f6-53c8-8556-a976891f3490
-- title:
--   AB: far est
-- statement:
--   The AB construction uses the far est property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/HilbertSchmidtNorms/AbsoluteL2OfLineChain.lean#L61-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/HilbertSchmidtNorms/AbsoluteL2OfLineChain.lean#L61-L236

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

theorem CompanionTheory.RgExh.Dec.L.AB.far_est (hLC : LineChain) (H : Hyp ε S m A ν τ r Z M c₁ R₀ C) (hn : 0 < n) (s : ℝ) (hs : s ≤ 0) (hL : ∀ f ∈ S, LevelF ε f s)
    (c'' : ℝ) (hc0 : 0 < c'') (hc1 : c'' ≤ 1) (j : Fin m) (hz : ∀ z ∈ Z j, z.re ≠ -(r j + s + c''))
    (U : Set (S7.UJ ε)) (hUm : MeasurableSet U) (hUK : ∀ g (k : S7.KG ε), g ∈ U → g * (k : S7.UJ ε) ∈ U)
    (hUτ : ∀ x : PSub ε (A j), (x : S7.UJ ε) ∈ U → c₁ * Real.log (Formalism.REAL.hs (S7.toM (x : S7.UJ ε))) ≤ τ j x)
    (R₂ : ℝ) (hR₂ : 1 ≤ R₂) (hR₂' : 1 ≤ c₁ * Real.log R₂) (w : ℝ) (hw1 : s ≤ w) (hw2 : w ≤ s + 2 * c₁ * c'')
    (f : Matrix (Fin n) (Fin n) ℂ → ℂ) (hf : f ∈ S) :
    ∫⁻ g : S7.UJ ε, (U ∩ {g | R₂ < Formalism.REAL.hs (S7.toM g)}).indicator (fun g => PsiK ε f w (S7.toM g)) g ∂Measure.haar < ⊤ := by sorry
