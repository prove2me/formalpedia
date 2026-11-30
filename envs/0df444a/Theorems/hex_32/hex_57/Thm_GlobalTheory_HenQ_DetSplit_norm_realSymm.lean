-- Prove2me | Theorems.hex_32.hex_57.Thm_GlobalTheory_HenQ_DetSplit_norm_realSymm
-- name    : GlobalTheory.HenQ.DetSplit.norm_realSymm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:29:23.823716+00:00
-- url     : https://prove2.me/theorems/3257a9aa-bb8c-5e98-88ae-a18fdfcfffc3
-- title:
--   Det Split: norm real Symm
-- statement:
--   The Det Split construction uses the norm real Symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleModuleInfId.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleModuleInfId.lean#L17-L23

import Mathlib
import Definitions.hex_39.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocPoly
import Definitions.hex_7d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleModuleInfId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Polynomial GroundTheory.Automorphic UpperTheory.V
open GlobalTheory.CuspRep (GA Af Ad ratGL finGL locGL pFin)
open UpperTheory.V.TR (Rinf Lie chart infGL pInf toL rmul invSet CuspSub)
open scoped ContDiff
open GlobalTheory.HenQ
open GlobalTheory GlobalTheory.HenQ GlobalTheory.HenQ.DetSplit
variable {K : Type} [Field K] [NumberField K] [IsTotallyReal K] {n : ℕ}
omit [NumberField K]

theorem GlobalTheory.HenQ.DetSplit.norm_realSymm (w : InfinitePlace K) (r : ℝ) :
    ‖((InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal w)).symm r : w.Completion)‖ = |r| := by sorry
