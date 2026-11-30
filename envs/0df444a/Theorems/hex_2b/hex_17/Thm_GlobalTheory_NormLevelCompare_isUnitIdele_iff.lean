-- Prove2me | Theorems.hex_2b.hex_17.Thm_GlobalTheory_NormLevelCompare_isUnitIdele_iff
-- name    : GlobalTheory.NormLevelCompare.isUnitIdele_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:34:54.960745+00:00
-- url     : https://prove2.me/theorems/2b179cfc-1035-5713-bc7a-a01f3b12bc35
-- title:
--   Norm Level Compare: is Unit Idele iff
-- statement:
--   The Norm Level Compare construction uses the is Unit Idele iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L277-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L277-L283

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable (e : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Af ≃ₐ[ℚ] IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Af)
  (he : ∀ a, e a ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.zHat ↔ a ∈ IndefiniteRowSideFullHecke.IdeleNormTraceForm.Zhat)
variable {K : Type} [Field K] [NumberField K]
include he

theorem GlobalTheory.NormLevelCompare.isUnitIdele_iff (s : (IndefiniteRowSideFullHecke.IdeleNormTraceForm.Adelic K)ˣ) :
    IndefiniteRowSideFullHecke.AdelicScalarMultiplier.IsUnitIdele (uK e K s) ↔ IndefiniteRowSideFullHecke.IdeleNormTraceForm.IsUnitIdele s := by sorry
