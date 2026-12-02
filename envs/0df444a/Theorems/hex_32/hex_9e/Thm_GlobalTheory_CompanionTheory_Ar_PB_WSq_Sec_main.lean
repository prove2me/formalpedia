-- Prove2me | Theorems.hex_32.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_main
-- name    : GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:29:47.285288+00:00
-- url     : https://prove2.me/theorems/329eea3f-3d49-526e-bc34-b2ef9adc9fb1
-- title:
--   Sec: main
-- statement:
--   The Sec construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentRowsBaseMetric.lean#L18-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentRowsBaseMetric.lean#L18-L30

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_7d.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentTwistedMeasureStatement
import Definitions.hex_07.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedChartHolomorphicStatement
import Definitions.hex_2e.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedChartHolomorphicAltBis
import Definitions.hex_5e.hex_75.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedChartCoordinatesRegularStatement
import Definitions.hex_48.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedChartContinuousProjectionStatement
import Definitions.hex_14.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedChartLocalCoordinatesStatement
import Definitions.hex_e7.hex_da.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedChartLocalCoordinatesAltBis
import Definitions.hex_ea.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentRowsBaseMetric
import Theorems.hex_48.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_main
import Theorems.hex_8f.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FV_main
import Theorems.hex_79.hex_6a.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_Pt_main
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_54.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_PB_IwBlock_main
import Theorems.hex_99.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_TorusAct_main
import Theorems.hex_a6.hex_9f.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_LForm_main
import Theorems.hex_34.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_LocGen_main
import Theorems.hex_13.hex_40.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_main
import Theorems.hex_3c.hex_06.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_PtBase_main
import Theorems.hex_52.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Scal_main
import Theorems.hex_4b.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_SncProd_main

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec

theorem GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.main : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (BM : BaseMetric M n) (τ : Ψ) (a b : Fin N) (k₀ : K) (ca cb : Fin N), (b : ℕ) = a + 1 → ((b : ℕ) < j ∨ j ≤ (a : ℕ)) → M.blk (τ, a) = some k₀ → (ca : ℕ) = lastCol N j a → (cb : ℕ) = ca + 1 → IsArithVar (mCoordIdeal y) (d + 2) → ∀ (RW : AnLogRes (mCoordIdeal (M.wCo (τ, a) k₀ ca cb RatFunc.X)) ⊤ (d + 2)) (pr : RW.X → BM.Rb.X) (hc : Continuous pr), IsWAtlas M BM.Rb τ a k₀ ca cb RW pr → ∃ (L' : LocPot RW.X) (v : RW.X → RW.X → ℂ) (Dg : Set RW.X) (cst : ℝ), IsPotential RW.A L' ∧ IsSection RW.A L' v ∧ IsSNC RW.A L' v ![1] ![Dg] ∧ IsSNC RW.A (BM.L.pullback pr hc + L') (fun x y => BM.s (pr x) (pr y) * v x y) (Fin.snoc BM.m 1) (Fin.snoc (fun k => pr ⁻¹' BM.W k) Dg) ∧ (∀ w, logNormSec L' v w ≤ 0) ∧ IsNormFn M τ a k₀ ca cb RW fun x => logNormSec L' v x + cst := by sorry
