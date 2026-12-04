-- Prove2me | Theorems.hex_0f.hex_13.Thm_GlobalTheory_JSW_Bialt_ec_eq_zero
-- name    : GlobalTheory.JSW.Bialt.ec_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:38:28.021014+00:00
-- url     : https://prove2.me/theorems/0f132180-f026-546e-9c10-7ad5a5945d62
-- title:
--   Bialt: ec eq zero
-- statement:
--   The Bialt construction uses the ec eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchurMulDetEqDet.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchurMulDetEqDet.lean#L30-L34

import Mathlib
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_9f.hex_7b.Def_Formalism_ArtinHasse_ArtinHasseProofs_SymmSeries
import Definitions.hex_44.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurMulDetEqDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.Bialt

theorem GlobalTheory.JSW.Bialt.ec_eq_zero {n : ℕ} (i : Fin n) {r : ℕ} (hr : n ≤ r) : ec n i r = 0 := by sorry
