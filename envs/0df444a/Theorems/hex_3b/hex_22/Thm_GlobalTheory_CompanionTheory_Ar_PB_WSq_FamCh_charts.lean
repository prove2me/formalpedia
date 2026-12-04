-- Prove2me | Theorems.hex_3b.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FamCh_charts
-- name    : GlobalTheory.CompanionTheory.Ar.PB.WSq.FamCh.charts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T04:04:42.191797+00:00
-- url     : https://prove2.me/theorems/3b225d54-cfc8-5671-92e8-4f9fdb81d344
-- title:
--   Fam Ch: charts
-- statement:
--   The Fam Ch construction uses the charts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentTwistedResolutionFifth.lean#L261-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentTwistedResolutionFifth.lean#L261-L346

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_37.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseVectorProperties
import Definitions.hex_68.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LiftToLogResolutionAnalytic
import Definitions.hex_5d.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticSpaceNonempty
import Definitions.hex_e5.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticProjectionBijective
import Definitions.hex_af.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphic
import Definitions.hex_05.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentPluckerOrbit
import Definitions.hex_f6.hex_29.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPointInMultiprojectivePoints
import Definitions.hex_28.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentTwistedResolutionThirdStatement
import Definitions.hex_9b.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseChartHolomorphicCompositionStatement
import Definitions.hex_c6.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentArithVarietyFirstStatement
import Definitions.hex_55.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentTwistedResolutionFifth
import Theorems.hex_e7.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.FamCh

theorem GlobalTheory.CompanionTheory.Ar.PB.WSq.FamCh.charts : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (BM : BaseMetric M n) (FA : FlagAn BM d) (τ : Ψ) (a b : Fin N) (k₀ : K) (ca cb : Fin N), (b : ℕ) = a + 1 → ((b : ℕ) < j ∨ j ≤ (a : ℕ)) → M.blk (τ, a) = some k₀ → (ca : ℕ) = lastCol N j a → (cb : ℕ) = ca + 1 → ∀ (RW : AnLogRes (mCoordIdeal (M.wCo (τ, a) k₀ ca cb RatFunc.X)) ⊤ (d + 2)) (q : Fin 2 → RW.X → FA.S.X), (∀ i, HoloMap RW.A FA.S.A (q i)) → (∀ x x₀, FA.Re.π x₀ = q 0 x → SameOrbit (FA.Re.R.lift x₀ x₀) (fstPt k₀ (RW.lift x x))) → (∀ x x₀, FA.Re.π x₀ = q 1 x → SameOrbit (FA.Re.R.lift x₀ x₀) (sndPt k₀ (RW.lift x x))) → (Function.Injective fun w => (q 0 w, q 1 w)) → ∀ (l : Fin BM.q) (Un : Set (Fin d → ℂ)) (H : Ψ → (Fin d → ℂ) → Matrix (Fin N) (Fin N) ℂ) (bp : (Fin d → ℂ) → BM.Rb.X), IsOpen Un → (∀ τ' r s, AnalyticOnNhd ℂ (fun w => H τ' w r s) Un) → ContinuousOn bp Un → (∀ k, AnalyticOnNhd ℂ (BM.Rb.A.chart k ∘ bp) (Un ∩ bp ⁻¹' (BM.Rb.A.chart k).source)) → (∀ w ∈ Un, bp w ∈ BM.O l \ bdry BM.s ∧ ∀ τ', IsBlockDiag j (H τ' w) ∧ (H τ' w).det ≠ 0) → ∃ (ΦY : (Fin (d + 1) → ℂ) → FA.S.X) (ΦW : (Fin (d + 2) → ℂ) → RW.X), ContinuousOn ΦY {z | Fin.tail z ∈ Un} ∧ (∀ k, AnalyticOnNhd ℂ (FA.S.A.chart k ∘ ΦY) ({z | Fin.tail z ∈ Un} ∩ ΦY ⁻¹' (FA.S.A.chart k).source)) ∧ ContinuousOn ΦW {z | Fin.tail (Fin.tail z) ∈ Un} ∧ (∀ k, AnalyticOnNhd ℂ (RW.A.chart k ∘ ΦW) ({z | Fin.tail (Fin.tail z) ∈ Un} ∩ ΦW ⁻¹' (RW.A.chart k).source)) ∧ (∀ z : Fin (d + 1) → ℂ, Fin.tail z ∈ Un → FA.pr (ΦY z) = bp (Fin.tail z) ∧ ∀ x₀, FA.Re.π x₀ = ΦY z → SameOrbit (FA.Re.R.lift x₀ x₀) (FC.flagPt M (BM.F l) (FC.bvec BM l (bp (Fin.tail z))) (Function.update (fun τ' => H τ' (Fin.tail z)) τ (H τ (Fin.tail z) * (1 + Matrix.single cb ca (z 0)))))) ∧ (∀ z : Fin (d + 2) → ℂ, Fin.tail (Fin.tail z) ∈ Un → SameOrbit (RW.lift (ΦW z) (ΦW z)) (FC.wVec M (BM.F l) (FC.bvec BM l (bp (Fin.tail (Fin.tail z)))) (Function.update (fun τ' => H τ' (Fin.tail (Fin.tail z))) τ (H τ (Fin.tail (Fin.tail z)) * (1 + Matrix.single cb ca (z 0)))) τ a k₀ ca cb (z 1 - z 0)) ∧ q 0 (ΦW z) = ΦY (Fin.cons (z 0) (Fin.tail (Fin.tail z))) ∧ q 1 (ΦW z) = ΦY (Fin.tail z)) := by sorry
