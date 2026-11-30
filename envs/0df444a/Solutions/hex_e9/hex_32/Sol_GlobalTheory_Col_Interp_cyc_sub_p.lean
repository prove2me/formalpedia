-- Prove2me | solution 1 for GlobalTheory.Col.Interp.cyc_sub_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:50:04.650861+00:00
-- url     : https://prove2.me/submissions/8a60c8f5-fcff-400a-93e5-35ccba0af047

import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_3c.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_XMulMemSpanOfColemanLevels
import Theorems.hex_ed.hex_e4.Thm_GlobalTheory_Col_Interp_cyc_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Col PowerSeries
open GlobalTheory GlobalTheory.Col GlobalTheory.Col.Interp
variable {R : Type} [CommRing R]
namespace GlobalTheory.Col.Interp
theorem _root_.solution (p n : ℕ) (hp : p.Prime) :
    ∃ u : PowerSeries R, cyc R p (n + 1) - (p : PowerSeries R) = u * ((1 + X : PowerSeries R) ^ (p ^ n) - 1) := by
  refine ⟨∑ i ∈ Finset.range p, ∑ l ∈ Finset.range i, ((1 + X : PowerSeries R) ^ (p ^ n)) ^ l, ?_⟩
  rw [cyc_succ p n hp, Finset.sum_mul]
  have : (p : PowerSeries R) = ∑ i ∈ Finset.range p, (1 : PowerSeries R) := by simp
  rw [this, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [geom_sum_mul]
end GlobalTheory.Col.Interp
