-- Prove2me | Theorems.hex_04.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepBlock_det_eq_sd_mul
-- name    : GlobalTheory.CompanionTheory.Ar.PB.StepBlock.det_eq_sd_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:57:58.275689+00:00
-- url     : https://prove2.me/theorems/041a6de6-1d59-5642-9275-265ea2f12ea5
-- title:
--   Step Block: det eq sd mul
-- statement:
--   The Step Block construction uses the det eq sd mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagPotentialBlockDecomposition.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagPotentialBlockDecomposition.lean#L36-L38

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialBlockDecomposition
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepBlock
variable {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.StepBlock.det_eq_sd_mul (T : Matrix (Fin N) (Fin N) ℂ) (Q : Fin N → Prop) [DecidablePred Q]
    (hz : ∀ a, ¬ Q a → ∀ b, Q b → T a b = 0) : T.det = sd T Q * sd T (fun a => ¬ Q a) := by sorry
