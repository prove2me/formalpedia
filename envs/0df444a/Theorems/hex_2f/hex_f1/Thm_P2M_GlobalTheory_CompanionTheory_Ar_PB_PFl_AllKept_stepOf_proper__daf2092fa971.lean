-- Prove2me | Theorems.hex_2f.hex_f1.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_PFl_AllKept_stepOf_proper__daf2092fa971
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_PB_PFl_AllKept_stepOf_proper__daf2092fa971
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:31:14.492122+00:00
-- url     : https://prove2.me/theorems/2ff1aee5-d871-544c-a707-f96166368720
-- title:
--   P2 M Global Theory Companion Theory Ar PB PFl All Kept step Of proper  daf2092fa971: P2 M Global Theory Companion Theory Ar PB PFl All Kept step Of proper  daf2092fa971
-- statement:
--   The P2 M Global Theory Companion Theory Ar PB PFl All Kept step Of proper  daf2092fa971 construction uses the P2 M Global Theory Companion Theory Ar PB PFl All Kept step Of proper  daf2092fa971 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CardPIdxEqChoose.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CardPIdxEqChoose.lean#L32-L39

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_77.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UpVApply
import Definitions.hex_9b.hex_17.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagDimensionIndexEquiv
import Definitions.hex_d2.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CardPIdxEqChoose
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
open GlobalTheory.CompanionTheory.Ar.PB.PFl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.PFl GlobalTheory.CompanionTheory.Ar.PB.PFl.AllKept
variable {Ψ : Type} {N j : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Ar_PB_PFl_AllKept_stepOf_proper__daf2092fa971 (hj : j ≤ N) {a b : Fin N} (hlt : b < a) (hblk : ((a : ℕ) < N - j ↔ (b : ℕ) < N - j)) :
    IsProperStep N j (stepOf N j b) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«PB».«PFl».«AllKept».«stepOf_proper'» := P2M_GlobalTheory_CompanionTheory_Ar_PB_PFl_AllKept_stepOf_proper__daf2092fa971
