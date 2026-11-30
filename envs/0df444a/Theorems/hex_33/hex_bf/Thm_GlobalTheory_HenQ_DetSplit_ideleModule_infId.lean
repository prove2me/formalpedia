-- Prove2me | Theorems.hex_33.hex_bf.Thm_GlobalTheory_HenQ_DetSplit_ideleModule_infId
-- name    : GlobalTheory.HenQ.DetSplit.ideleModule_infId
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:29:03.224545+00:00
-- url     : https://prove2.me/theorems/33bfa00e-c6f5-55e6-84bd-dc626e245dcf
-- title:
--   Det Split: idele Module inf Id
-- statement:
--   The Det Split construction uses the idele Module inf Id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleModuleInfId.lean#L25-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleModuleInfId.lean#L25-L40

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

theorem GlobalTheory.HenQ.DetSplit.ideleModule_infId (u : (Rinf K)ˣ) :
    (GroundTheory.Global.IdeleGroup.ideleModule K (UpperTheory.V.TR.infId K u) : ℝ) = ∏ w, |u.val w| := by sorry
