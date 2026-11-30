-- Prove2me | solution 1 for GlobalTheory.exists_eq_coord_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:06:04.243997+00:00
-- url     : https://prove2.me/submissions/2abc0138-a3b0-4b4a-a630-ebae1ac7d300

import Mathlib
import Definitions.hex_47.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SmulOneLeAndLeSmulOneIffEigenvalues
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NeZeroOnHyperplaneOfEventuallyNeZero
import Theorems.hex_03.hex_00.Thm_GlobalTheory_update_mem_polydisc
import Theorems.hex_54.hex_3e.Thm_GlobalTheory_exists_eq_coord_mul_of_vanishing
import Theorems.hex_a7.hex_ce.Thm_GlobalTheory_differentiableOn_comp_update_polydisc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open Filter Metric Function
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℝ}
namespace GlobalTheory
theorem _root_.solution {f : (ι → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (univ.pi fun j => ball 0 (r j))) (i : ι) {a : ι → ℂ}
    (ha : a ∈ univ.pi fun j => ball (0 : ℂ) (r j))
    (h0 : ∀ t ∈ ball (0 : ℂ) (r i), t ≠ 0 → f (update a i t) ≠ 0) :
    ∃ (m : ℕ) (g : (ι → ℂ) → ℂ), DifferentiableOn ℂ g (univ.pi fun j => ball 0 (r j)) ∧
      (∀ z ∈ univ.pi fun j => ball (0 : ℂ) (r j), f z = z i ^ m * g z) ∧
      ∃ z ∈ univ.pi fun j => ball (0 : ℂ) (r j), g (update z i 0) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hr : ball (0 : ℂ) (r i) ∈ 𝓝 0 := ball_mem_nhds _ (pos_of_mem_ball (ha i trivial))
  have key : ∀ m : ℕ, ∃ g : (ι → ℂ) → ℂ, DifferentiableOn ℂ g (univ.pi fun j => ball 0 (r j)) ∧
      ∀ z ∈ univ.pi fun j => ball (0 : ℂ) (r j), f z = z i ^ m * g z := by
    intro m
    induction m with
    | zero => exact ⟨f, hf, fun z _ => by simp⟩
    | succ m ih =>
      obtain ⟨g, hg, hfg⟩ := ih
      obtain ⟨g', hg', hgg'⟩ := exists_eq_coord_mul_of_vanishing hg i (hcon m g hg hfg)
      exact ⟨g', hg', fun z hz => by rw [hfg z hz, hgg' z hz, pow_succ, mul_assoc]⟩
  have hA := (differentiableOn_comp_update_polydisc hf i ha).analyticAt hr
  have htop : analyticOrderAt (fun t => f (update a i t)) 0 = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.2 fun m => (natCast_le_analyticOrderAt hA).2 ?_
    obtain ⟨g, hg, hfg⟩ := key m
    refine ⟨_, (differentiableOn_comp_update_polydisc hg i ha).analyticAt hr, ?_⟩
    filter_upwards [hr] with t ht
    simp [hfg _ (update_mem_polydisc ha ht)]
  rw [analyticOrderAt_eq_top] at htop
  obtain ⟨t, ht0, ht1, ht2⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ)).and
    ((htop.and hr).filter_mono nhdsWithin_le_nhds)).exists
  exact h0 t ht2 ht0 ht1
end GlobalTheory
