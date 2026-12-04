-- Prove2me | solution 1 for GlobalTheory.QLog.Chart.hasPeriod_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:34:20.817079+00:00
-- url     : https://prove2.me/submissions/d44cca04-7259-4f6b-8b0e-ecb938619358

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Theorems.hex_64.hex_ab.Thm_GlobalTheory_QLog_HasVal_unique
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries TensorProduct
open GlobalTheory GlobalTheory.QLog
open GlobalTheory.Katz GlobalTheory.PDivGroup GlobalTheory.Sandwich
open GlobalTheory.QLog.Chart
variable {p : ℕ} {O B Q : Type} [CommRing O] [CommRing B] [CommRing Q] {G : PDivGroup p O} {d : ℕ}
  (c : _root_.GlobalTheory.QLog.Chart G d)
namespace GlobalTheory.QLog.Chart
theorem _root_.solution [Algebra B Q] {θ : B →+* O} (h : IsFrame p Q θ) (t : G.Tate)
    (f : MvPowerSeries (Fin d) Q) (y : B) :
    c.HasPeriod θ t f y ↔ ∀ (n : ℕ) (z : Fin d → B), (∀ i, θ (z i) = t.pt n (c.x n i)) →
      ∃ q : Q, HasVal p z f q ∧ ∃ b : B, (p : Q) ^ n * q = algebraMap B Q (y + p ^ n * b) := by
  refine ⟨fun H n z hz => ?_, fun H => ⟨fun n z hz => (H n z hz).imp fun _ hq => hq.1,
    fun n z q hz hq => ?_⟩⟩
  · obtain ⟨q, hq⟩ := H.1 n z hz
    exact ⟨q, hq, H.2 n z q hz hq⟩
  · obtain ⟨q', hq', hb⟩ := H n z hz
    rwa [HasVal.unique h hq hq']
end GlobalTheory.QLog.Chart
