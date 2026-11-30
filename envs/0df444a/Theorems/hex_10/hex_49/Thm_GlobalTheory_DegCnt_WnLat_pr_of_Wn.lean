-- Prove2me | Theorems.hex_10.hex_49.Thm_GlobalTheory_DegCnt_WnLat_pr_of_Wn
-- name    : GlobalTheory.DegCnt.WnLat.pr_of_Wn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:46:34.415555+00:00
-- url     : https://prove2.me/theorems/1049d0ef-4da2-55e8-a81c-b0752133b8c8
-- title:
--   Wn Lat: pr of Wn
-- statement:
--   The Wn Lat construction uses the pr of Wn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUnimodularTraceOnMiddleSpaceLift.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUnimodularTraceOnMiddleSpaceLift.lean#L27-L28

import Mathlib
import Definitions.hex_07.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AtPBijective
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularTraceOnMiddleSpaceLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory.DegVol.RefCov
noncomputable section
open Formalism.HermitianLatticeCounting.P
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.WnLat
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)

theorem GlobalTheory.DegCnt.WnLat.pr_of_Wn {y : V} (hy : y ∈ N.Wn) : pr N y = y := by sorry
