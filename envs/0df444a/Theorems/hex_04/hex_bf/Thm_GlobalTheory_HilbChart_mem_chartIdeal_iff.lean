-- Prove2me | Theorems.hex_04.hex_bf.Thm_GlobalTheory_HilbChart_mem_chartIdeal_iff
-- name    : GlobalTheory.HilbChart.mem_chartIdeal_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:14:26.066049+00:00
-- url     : https://prove2.me/theorems/04bf9f26-f764-58d8-bc0a-6fcb0d3ba1eb
-- title:
--   Hilb Chart: mem chart Ideal iff
-- statement:
--   The Hilb Chart construction uses the mem chart Ideal iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartOfQuotient.lean#L92-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartOfQuotient.lean#L92-L106

import Mathlib
import Definitions.hex_88.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOfQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.HilbChart
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {N r : ℕ}
  (e : Module.Basis (Fin N) A B) (σ : Fin r ↪ Fin N) {S : Type} [CommRing S] [Algebra A S]

theorem GlobalTheory.HilbChart.mem_chartIdeal_iff {c : Fin N → Fin r → S} (hc : IsChart e σ c) (y : S ⊗[A] B) :
    y ∈ chartIdeal e σ c ↔ coord e c y = 0 := by sorry
