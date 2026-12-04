-- Prove2me | Theorems.hex_24.hex_ec.Thm_GlobalTheory_GprimUnder_mem_divs_iff
-- name    : GlobalTheory.GprimUnder.mem_divs_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:01:59.87485+00:00
-- url     : https://prove2.me/theorems/24ec0c24-48f0-5f0b-b1d2-4ea20bc61117
-- title:
--   Gprim Under: mem divs iff
-- statement:
--   The Gprim Under construction uses the mem divs iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsTypePrimeUnderEq.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsTypePrimeUnderEq.lean#L22-L30

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubOneMemMapOfEq
import Definitions.hex_01.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTypePrimeUnderEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.GprimUnder

theorem GlobalTheory.GprimUnder.mem_divs_iff {A : Type} [CommRing A] [IsDedekindDomain A] {a : A} (ha : a ≠ 0) (P : HeightOneSpectrum A) :
    P ∈ divs a ↔ a ∈ P.asIdeal := by sorry
