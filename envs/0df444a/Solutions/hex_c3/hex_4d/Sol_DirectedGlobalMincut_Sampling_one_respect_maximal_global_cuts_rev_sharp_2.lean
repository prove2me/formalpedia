-- Prove2me | solution 2 for DirectedGlobalMincut.Sampling.one_respect_maximal_global_cuts_rev_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:20:44.954694+00:00
-- url     : https://prove2.me/submissions/7d9e6255-094a-47dd-abdb-40d5fbc0805b

import Mathlib
import Theorems.hex_9c.hex_79.Thm_DirectedGlobalMincut_Sampling_one_respect_minimal_global_cuts_sharp

open Classical
open DirectedGlobalMincut.Sampling
open BasicPackArb.Main

namespace OMRS

variable {n m : ℕ}

lemma rev_entering (G : Graph n m) (S : Finset (Fin n)) :
    (reverseGraph G).enteringArcs (Finset.univ \ S) = G.enteringArcs S := by
  ext e
  simp only [Digraph.enteringArcs, reverseGraph, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_univ, true_and, not_not]
  tauto

lemma cc (U : Finset (Fin n)) : Finset.univ \ (Finset.univ \ U) = U := by
  ext; simp

lemma rev_entering' (G : Graph n m) (U : Finset (Fin n)) :
    (reverseGraph G).enteringArcs U = G.enteringArcs (Finset.univ \ U) := by
  have := rev_entering G (Finset.univ \ U)
  rwa [cc] at this

lemma isCut_compl (U : Finset (Fin n)) : IsCut U → IsCut (Finset.univ \ U) := by
  rintro ⟨hne, hnu⟩
  refine ⟨?_, ?_⟩
  · by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact hnu (Finset.eq_univ_of_forall fun v => h (Finset.mem_univ v))
  · intro h
    obtain ⟨u, hu⟩ := hne
    have : u ∈ Finset.univ \ U := by rw [h]; exact Finset.mem_univ u
    simp [hu] at this

lemma minCut_rev (G : Graph n m) (w : Fin m → ℝ) (U : Finset (Fin n)) :
    IsMinimumCut (reverseGraph G) w U ↔ IsMinimumCut G w (Finset.univ \ U) := by
  constructor
  · rintro ⟨hc, hm⟩
    refine ⟨isCut_compl U hc, fun W hW => ?_⟩
    have := hm _ (isCut_compl W hW)
    unfold cutWeight at this ⊢
    rwa [rev_entering', rev_entering', cc] at this
  · rintro ⟨hc, hm⟩
    have hc' : IsCut U := by have := isCut_compl _ hc; rwa [cc] at this
    refine ⟨hc', fun W hW => ?_⟩
    have := hm _ (isCut_compl W hW)
    unfold cutWeight at this ⊢
    rwa [rev_entering', rev_entering']

end OMRS

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (q : Fin m → ℝ) (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree (reverseGraph G) r T → ∀ T' ∈ (κ T).support, IsTree (reverseGraph G) r T')
    (hκE : ∀ T, IsTree (reverseGraph G) r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (hq : ∀ S, IsMinimumCut G w S → ∑ e ∈ G.enteringArcs S, q e ≤ 1)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree (reverseGraph G) r T₀) (t : ℕ) :
    ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
      (if ∃ S, IsMinimumCut G w S ∧ (∀ S', IsMinimumCut G w S' → S ⊆ S' → S' = S) ∧
          r ∈ S ∧ ¬ OneRespects (reverseGraph G) T (Finset.univ \ S) then 1 else 0) ≤
      ((n : ℝ) - 1) / 2 * ((2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 2)) := by
  have hq' : ∀ U, IsMinimumCut (reverseGraph G) w U →
      ∑ e ∈ (reverseGraph G).enteringArcs U, q e ≤ 1 := by
    intro U hU
    rw [OMRS.rev_entering']
    exact hq _ ((OMRS.minCut_rev G w U).1 hU)
  refine le_trans ?_ (one_respect_minimal_global_cuts_sharp (reverseGraph G) r w hw q κ hκT hκE hq'
    T₀ hT₀ t)
  apply Finset.sum_le_sum
  intro T _
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  split_ifs with h1 h2 h2
  · exact le_refl _
  · exfalso
    obtain ⟨S, hS, hmax, hr, hn⟩ := h1
    apply h2
    refine ⟨Finset.univ \ S, (OMRS.minCut_rev G w _).2 (by rwa [OMRS.cc]), ?_, by simp [hr], hn⟩
    intro U' hU' hsub
    have hG := (OMRS.minCut_rev G w U').1 hU'
    have hsup : S ⊆ Finset.univ \ U' := by
      intro v hv
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      intro hvU
      have := hsub hvU
      simp [hv] at this
    have := hmax _ hG hsup
    rw [← this, OMRS.cc]
  · exact zero_le_one
  · exact le_refl _
