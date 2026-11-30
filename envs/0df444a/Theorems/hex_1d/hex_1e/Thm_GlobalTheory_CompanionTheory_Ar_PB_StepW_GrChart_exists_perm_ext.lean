-- Prove2me | Theorems.hex_1d.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GrChart_exists_perm_ext
-- name    : GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart.exists_perm_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:02:26.710739+00:00
-- url     : https://prove2.me/theorems/1d1ef20a-d36e-5cb9-9ec4-02211c3a9fc7
-- title:
--   Gr Chart: exists perm ext
-- statement:
--   The Gr Chart construction uses the exists perm ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsPermOfRange.lean#L41-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsPermOfRange.lean#L41-L55

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_60.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPermOfRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart
variable {N m : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart.exists_perm_ext (A : Finset (Fin N)) (f e : Fin m → Fin N) (hf : Function.Injective f)
    (he : Function.Injective e) (hfA : ∀ s, f s ∈ A) (heA : ∀ s, e s ∈ A) :
    ∃ π : Equiv.Perm (Fin N), (∀ s, π (f s) = e s) ∧ (∀ c, c ∉ A → π c = c) ∧ ∀ c ∈ A, π c ∈ A := by sorry
