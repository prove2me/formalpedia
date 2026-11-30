-- Prove2me | solution 1 for GlobalTheory.SchwartzWeakSeq.eventually_norm_lt_on_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:46:00.367821+00:00
-- url     : https://prove2.me/submissions/c47d9a38-573d-47e3-83e6-0637005e149d

import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
import Definitions.hex_31.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakBoundedSchwartzTendsto

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory
open GlobalTheory.SchwartzWeakSeq
namespace GlobalTheory.SchwartzWeakSeq
theorem _root_.solution {V G : Type} [NormedAddCommGroup V] [NormedAddCommGroup G]
    (h : ℕ → V → G) (L : ℝ) (hL0 : 0 ≤ L) (hL : ∀ j x y, ‖h j x - h j y‖ ≤ L * ‖x - y‖)
    (hp : ∀ x, Tendsto (fun j => h j x) atTop (𝓝 0)) (K : Set V) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ x ∈ K, ‖h j x‖ < ε := by
  set δ := ε / (2 * (L + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1 hK.totallyBounded δ hδ
  have hev : ∀ᶠ j in atTop, ∀ c ∈ t, ‖h j c‖ < ε / 2 := by
    rw [Filter.eventually_all_finite ht]
    intro c _
    exact (tendsto_zero_iff_norm_tendsto_zero.1 (hp c)).eventually (gt_mem_nhds (by linarith))
  filter_upwards [hev] with j hj x hx
  obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 (hcov hx)
  have h1 := hL j x c
  have h2 : ‖x - c‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hxc
  have h3 : L * ‖x - c‖ ≤ (L + 1) * δ := by nlinarith [norm_nonneg (x - c)]
  have h4 : (L + 1) * δ = ε / 2 := by rw [hδdef]; field_simp; try ring
  have h5 := norm_sub_norm_le (h j x) (h j c)
  have h6 := hj c hc
  linarith
end GlobalTheory.SchwartzWeakSeq
