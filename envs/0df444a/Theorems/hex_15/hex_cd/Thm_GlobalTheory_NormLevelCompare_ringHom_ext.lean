-- Prove2me | Theorems.hex_15.hex_cd.Thm_GlobalTheory_NormLevelCompare_ringHom_ext
-- name    : GlobalTheory.NormLevelCompare.ringHom_ext
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:35:10.910606+00:00
-- url     : https://prove2.me/theorems/15cd7412-d7e0-5f1d-ab43-a520604b20ef
-- title:
--   Norm Level Compare: ring Hom ext
-- statement:
--   The Norm Level Compare construction uses the ring Hom ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L474-L478
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L474-L478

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
variable {K : Type} [Field K] [NumberField K] {d : ℕ} {δ : K}

theorem GlobalTheory.NormLevelCompare.ringHom_ext (hK : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.IsQuadField K d δ) {L : Type} [Field L] [CharZero L]
    {f g : K →+* L} (h : f δ = g δ) : f = g := by sorry
