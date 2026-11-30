-- Prove2me | Theorems.hex_2b.hex_4c.Thm_GlobalTheory_HilbChart_isChart_univChart
-- name    : GlobalTheory.HilbChart.isChart_univChart
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:17:22.90819+00:00
-- url     : https://prove2.me/theorems/2b4c0e2d-ebc3-4d26-b38d-b2e40623875e
-- title:
--   Hilb Chart: is Chart univ Chart
-- statement:
--   The Hilb Chart construction uses the is Chart univ Chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartOfQuotient.lean#L243-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartOfQuotient.lean#L243-L250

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
variable {S' : Type} [CommRing S'] [Algebra A S']

theorem GlobalTheory.HilbChart.isChart_univChart : IsChart e σ (univChart e σ) := by sorry
