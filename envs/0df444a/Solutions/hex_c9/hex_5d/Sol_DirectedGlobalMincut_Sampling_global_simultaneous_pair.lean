-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.global_simultaneous_pair
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:49:06.455343+00:00
-- url     : https://prove2.me/submissions/1530c815-f89d-4601-89b6-278bb8b8908a

import Mathlib
import Theorems.hex_dc.hex_08.Thm_DirectedGlobalMincut_Sampling_one_respect_minimal_global_cuts
import Theorems.hex_a9.hex_78.Thm_DirectedGlobalMincut_Sampling_one_respect_maximal_global_cuts_rev
import Theorems.hex_e0.hex_60.Thm_DirectedGlobalMincut_Sampling_edmonds_dominated_point_real
import Theorems.hex_b8.hex_b2.Thm_DirectedGlobalMincut_Sampling_marginal_contraction_kernel
import Theorems.hex_19.hex_ac.Thm_DirectedGlobalMincut_Sampling_iterated_marginal_contraction

open Classical
open DirectedGlobalMincut.Sampling
open BasicPackArb.Main

namespace GSP

variable {n m : ℕ}

lemma exists_good (H : Graph n m) (r : Fin n) (q : Fin m → ℝ) (hdom : Dominates H r q)
    (P : Finset (Fin m) → Prop)
    (hb : ∀ κ : Finset (Fin m) → PMF (Finset (Fin m)),
      (∀ T, IsTree H r T → ∀ T' ∈ (κ T).support, IsTree H r T') →
      (∀ T, IsTree H r T → ∀ e,
        ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2) →
      ∀ T₀, IsTree H r T₀ → ∀ t : ℕ,
        ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
          (if ¬ P T then 1 else 0) ≤ ((n : ℝ) - 1) * ((2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 2))) :
    ∃ T, IsTree H r T ∧ P T := by
  obtain ⟨κ, hκT, hκE⟩ := marginal_contraction_kernel H r q hdom
  obtain ⟨-, x, hx, -⟩ := hdom
  have hne : ({x | ∃ T, IsTree H r T ∧ x = incidence T} : Set (Fin m → ℝ)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have : x ∈ arborescencePolytope H r := hx
    simp only [arborescencePolytope, h, convexHull_empty] at this
    exact this
  obtain ⟨_, T₀, hT₀, -⟩ := hne
  set K : ℝ := ((n : ℝ) - 1) * ((n : ℝ) - 2) with hK
  have hK0 : 0 ≤ K := by
    rcases Nat.lt_or_ge n 2 with hn | hn
    · rcases Nat.lt_or_ge n 1 with h0 | h0
      · have : (n : ℝ) = 0 := by exact_mod_cast (by omega : n = 0)
        rw [hK, this]; norm_num
      · have : (n : ℝ) = 1 := by exact_mod_cast (by omega : n = 1)
        rw [hK, this]; norm_num
    · have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      rw [hK]; nlinarith
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (K + 1))
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hbound := hb κ hκT hκE T₀ hT₀ t
  have hlt : ((n : ℝ) - 1) * ((2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 2)) < 1 := by
    have e : ((n : ℝ) - 1) * ((2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 2)) = K * (2 : ℝ)⁻¹ ^ t := by
      rw [hK]; ring
    rw [e]
    have hpos : 0 < K + 1 := by linarith
    have h2 : (2 : ℝ)⁻¹ ^ t * (K + 1) < 1 := by
      rw [lt_div_iff₀ hpos] at ht; linarith
    have h3 : 0 ≤ (2 : ℝ)⁻¹ ^ t := by positivity
    nlinarith
  set μ := (fun μ => μ.bind κ)^[t] (PMF.pure T₀) with hμ
  have hsum : ∑ T, (μ T).toReal = 1 := by
    have h1' : ∑ T, μ T = 1 := by
      rw [← tsum_fintype (L := SummationFilter.unconditional _)]; exact PMF.tsum_coe μ
    rw [← ENNReal.toReal_sum (fun T _ => PMF.apply_ne_top μ T), h1', ENNReal.toReal_one]
  by_contra hno
  push Not at hno
  have hall : ∑ T, (μ T).toReal * (if ¬ P T then 1 else 0) = 1 := by
    refine Eq.trans (Finset.sum_congr rfl fun T _ => ?_) hsum
    by_cases h0 : μ T = 0
    · simp [h0]
    · have htree := (iterated_marginal_contraction H r q κ hκT hκE T₀ hT₀ t).1 T
        ((PMF.mem_support_iff _ _).2 h0)
      rw [if_pos (hno T htree), mul_one]
  linarith

lemma rev_entering (G : Graph n m) (S : Finset (Fin n)) :
    (reverseGraph G).enteringArcs (Finset.univ \ S) = G.enteringArcs S := by
  ext e
  simp only [Digraph.enteringArcs, reverseGraph, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_univ, true_and, not_not]
  tauto

lemma cc (U : Finset (Fin n)) : Finset.univ \ (Finset.univ \ U) = U := by
  ext; simp

end GSP

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (lam : ℝ) (hlam : 0 < lam)
    (hcut : ∀ S, IsCut S → lam ≤ ∑ e ∈ G.enteringArcs S, w e)
    (hmin : ∀ S, IsMinimumCut G w S → ∑ e ∈ G.enteringArcs S, w e = lam) :
    ∃ T T', IsTree G r T ∧ IsTree (reverseGraph G) r T' ∧
      (∀ S, IsMinimumCut G w S → (∀ S', IsMinimumCut G w S' → S' ⊆ S → S' = S) →
        r ∉ S → OneRespects G T S) ∧
      (∀ S, IsMinimumCut G w S → (∀ S', IsMinimumCut G w S' → S ⊆ S' → S' = S) →
        r ∈ S → OneRespects (reverseGraph G) T' (Finset.univ \ S)) := by
  have hq : ∀ S, IsMinimumCut G w S → ∑ e ∈ G.enteringArcs S, w e / lam ≤ 1 := by
    intro S hS
    rw [← Finset.sum_div, hmin S hS, div_self hlam.ne']
  -- domination in G
  have hdomG : Dominates G r (fun e => w e / lam) := by
    obtain ⟨x, hx, hxq⟩ := edmonds_dominated_point_real G r w hw lam hlam
      (fun U hU => hcut U ⟨hU.1, fun h => hU.2 (h ▸ Finset.mem_univ r)⟩)
    exact ⟨fun e => div_nonneg (hw e) hlam.le, x, hx, hxq⟩
  have hdomR : Dominates (reverseGraph G) r (fun e => w e / lam) := by
    obtain ⟨x, hx, hxq⟩ := edmonds_dominated_point_real (reverseGraph G) r w hw lam hlam
      (fun U hU => by
        have hc : IsCut (Finset.univ \ U) := by
          refine ⟨⟨r, by simp [hU.2]⟩, fun h => ?_⟩
          obtain ⟨u, hu⟩ := hU.1
          have : u ∈ Finset.univ \ U := by rw [h]; exact Finset.mem_univ u
          simp [hu] at this
        have := hcut _ hc
        rwa [← GSP.rev_entering, GSP.cc] at this)
    exact ⟨fun e => div_nonneg (hw e) hlam.le, x, hx, hxq⟩
  obtain ⟨T, hT, hP⟩ := GSP.exists_good G r _ hdomG
    (fun T => ∀ S, IsMinimumCut G w S → (∀ S', IsMinimumCut G w S' → S' ⊆ S → S' = S) →
        r ∉ S → OneRespects G T S)
    (fun κ hκT hκE T₀ hT₀ t => by
      have hb := one_respect_minimal_global_cuts G r w hw _ κ hκT hκE hq T₀ hT₀ t
      refine le_trans (Finset.sum_le_sum fun T _ =>
        mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg) hb
      split_ifs with h1 h2 h2
      all_goals first
        | (exfalso; beta_reduce at h1; push Not at h1; obtain ⟨S, a, b, c, d⟩ := h1;
           exact h2 ⟨S, a, b, c, d⟩)
        | norm_num)
  obtain ⟨T', hT', hP'⟩ := GSP.exists_good (reverseGraph G) r _ hdomR
    (fun T => ∀ S, IsMinimumCut G w S → (∀ S', IsMinimumCut G w S' → S ⊆ S' → S' = S) →
        r ∈ S → OneRespects (reverseGraph G) T (Finset.univ \ S))
    (fun κ hκT hκE T₀ hT₀ t => by
      have hb := one_respect_maximal_global_cuts_rev G r w hw _ κ hκT hκE hq T₀ hT₀ t
      refine le_trans (Finset.sum_le_sum fun T _ =>
        mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg) hb
      split_ifs with h1 h2 h2
      all_goals first
        | (exfalso; beta_reduce at h1; push Not at h1; obtain ⟨S, a, b, c, d⟩ := h1;
           exact h2 ⟨S, a, b, c, d⟩)
        | norm_num)
  exact ⟨T, T', hT, hT', hP, hP'⟩
