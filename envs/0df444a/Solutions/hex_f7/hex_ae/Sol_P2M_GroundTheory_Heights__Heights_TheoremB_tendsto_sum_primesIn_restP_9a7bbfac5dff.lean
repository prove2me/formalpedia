-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_tendsto_sum_primesIn_restP_9a7bbfac5dff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:40:54.698101+00:00
-- url     : https://prove2.me/submissions/14624ee1-c568-4ea6-b9d6-6f6b7443410a

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_53.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_TendstoSumPrimesInRestP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open Finset Filter Topology
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution {d : IndexData} (S : EndSystem d) (B0 : ℕ)
    (Q : ℕ → Fin d.f → XPoly d)
    (h : Summable (fun p : primesAbove S B0 => |rest₂ d S.vol p (S.frob p) Q|)) :
    Tendsto (fun B : ℕ => ∑ p ∈ primesIn S B0 B, rest₂ d S.vol p (S.frob p) Q) atTop
      (𝓝 (restTot S B0 Q)) := by
  set g : ℕ → ℝ := fun p => rest₂ d S.vol p (S.frob p) Q with hg
  have hs : Summable (fun p : primesAbove S B0 => g p) := summable_abs_iff.1 h
  have hi : Summable ((primesAbove S B0).indicator g) := summable_subtype_iff_indicator.1 hs
  have ht : restTot S B0 Q = ∑' p, (primesAbove S B0).indicator g p := by
    rw [restTot]
    exact _root_.tsum_subtype (primesAbove S B0) g
  rw [ht]
  refine (hi.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr ?_
  intro B
  classical
  have hset : primesIn S B0 B = (range (B + 1)).filter (fun p => p ∈ primesAbove S B0) := by
    ext p
    rw [primesIn, Finset.mem_filter, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range]
    have hm : p ∈ primesAbove S B0 ↔ p.Prime ∧ ¬ p ∣ S.level ∧ B0 < p := Iff.rfl
    rw [hm]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨by omega, h3, h4, h1⟩
    · rintro ⟨h1, h3, h4, h5⟩
      exact ⟨⟨h5, by omega⟩, h3, h4⟩
  rw [Function.comp_apply, hset, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Set.indicator_apply]
end GroundTheory.Heights₂.Heights.TheoremB
