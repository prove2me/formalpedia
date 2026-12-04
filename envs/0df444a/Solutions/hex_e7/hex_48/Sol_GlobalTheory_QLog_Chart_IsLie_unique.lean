-- Prove2me | solution 1 for GlobalTheory.QLog.Chart.IsLie.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:21:46.015443+00:00
-- url     : https://prove2.me/submissions/d131dfc1-2cc4-4b90-9462-cdc55aeba8ae

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Theorems.hex_66.hex_65.Thm_GlobalTheory_QLog_In_top_iff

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
variable {c}
namespace GlobalTheory.QLog.Chart
namespace IsLie
theorem _root_.solution [Algebra O Q] [IsHausdorff (Ideal.span {(p : O)}) O]
    {f : MvPowerSeries (Fin d) Q} {l l' : G.dual.Lie} (h1 : c.IsLie f l) (h2 : c.IsLie f l') :
    l = l' := by
  refine LinearMap.ext fun w => sub_eq_zero.1
    (IsHausdorff.haus' (I := Ideal.span {(p : O)}) _ fun n => ?_)
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, sub_zero]
  obtain ⟨φ, hφ⟩ := AugCot.d_surjective _ (w.1 n)
  obtain ⟨s, hs⟩ := In.top_iff.1 (h1.1 n)
  have := dvd_sub (h1.2 n w φ s hφ hs) (h2.2 n w φ s hφ hs)
  rwa [sub_sub_sub_cancel_right] at this
end IsLie
end GlobalTheory.QLog.Chart
