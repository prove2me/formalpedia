-- Prove2me | solution 1 for KallMayerSLP.Bonferroni.eq_3_16_hunter_bound
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:58:59.748554+00:00
-- url     : https://prove2.me/submissions/52b94f43-8620-43d4-8303-50f7d3a451ae

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open MeasureTheory
namespace KallMayerSLP.Bonferroni

/-- Hunter's bound: for any choice of indices `[j] ∈ {1, …, j - 1}`, `j = 2, …, r`,
`ℙ(B₁ ∪ ⋯ ∪ B_r) = ℙ(B₁) + ∑_{j=2}^r ℙ(B₁^c ∩ ⋯ ∩ B_{j-1}^c ∩ B_j)
  ≤ ℙ(B₁) + ∑_{j=2}^r ℙ(B_{[j]}^c ∩ B_j) = ∑_{j=1}^r ℙ(B_j) - ∑_{j=2}^r ℙ(B_{[j]} ∩ B_j)`.

Kall & Mayer, *Stochastic Linear Programming* (2005), Chapter 4, eq. (3.16), p.290 (PDF 299).

**Formalization Note.** The book's index `1` is `⟨0, hr⟩ : Fin r`, and `j = 2, …, r` is the set of
`j : Fin r` with `0 < (j : ℕ)`. The choice `[·]` is a function `parent : Fin r → Fin r` of which only
the values at those `j` are used, with `parent j < j`. -/
theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {r : ℕ} (hr : 1 ≤ r) (B : Fin r → Set Ω) (hB : ∀ i, MeasurableSet (B i))
    (parent : Fin r → Fin r) (hparent : ∀ j : Fin r, 0 < (j : ℕ) → parent j < j) :
    μ.real (⋃ i, B i) =
        μ.real (B ⟨0, hr⟩) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin r => 0 < (j : ℕ)),
            μ.real ((⋂ i, ⋂ (_ : i < j), (B i)ᶜ) ∩ B j) ∧
      μ.real (B ⟨0, hr⟩) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin r => 0 < (j : ℕ)),
            μ.real ((⋂ i, ⋂ (_ : i < j), (B i)ᶜ) ∩ B j) ≤
        μ.real (B ⟨0, hr⟩) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin r => 0 < (j : ℕ)),
            μ.real ((B (parent j))ᶜ ∩ B j) ∧
      μ.real (B ⟨0, hr⟩) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin r => 0 < (j : ℕ)),
            μ.real ((B (parent j))ᶜ ∩ B j) =
        ∑ j, μ.real (B j) -
          ∑ j ∈ Finset.univ.filter (fun j : Fin r => 0 < (j : ℕ)),
            μ.real (B (parent j) ∩ B j)  := by
  classical
  have hsplit : ∀ f : Fin r → ℝ, ∑ j, f j = f ⟨0, hr⟩ + ∑ j ∈ Finset.univ.filter (fun j : Fin r => 0 < (j : ℕ)), f j := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin r => 0 < (j : ℕ)) f]
    have : Finset.univ.filter (fun j : Fin r => ¬ 0 < (j : ℕ)) = {⟨0, hr⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [this, Finset.sum_singleton, add_comm]
  have hD : ∀ j : Fin r, disjointed B j = (⋂ i, ⋂ (_ : i < j), (B i)ᶜ) ∩ B j := by
    intro j
    rw [disjointed_eq_inf_compl]
    ext x
    simp [Set.mem_iInter, and_comm]
  have hDm : ∀ j, MeasurableSet (disjointed B j) := fun j => by
    rw [hD]
    exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (hB i).compl).inter (hB j)
  have hD0 : disjointed B ⟨0, hr⟩ = B ⟨0, hr⟩ := by
    rw [hD]
    ext x
    simp [Fin.lt_def]
  have h1 : μ.real (⋃ i, B i) = μ.real (B ⟨0, hr⟩) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin r => 0 < (j : ℕ)), μ.real ((⋂ i, ⋂ (_ : i < j), (B i)ᶜ) ∩ B j) := by
    rw [← iUnion_disjointed]
    have := measureReal_biUnion_finset (μ := μ) (s := (Finset.univ : Finset (Fin r))) (f := disjointed B)
      (fun a _ b _ hab => disjoint_disjointed B hab) (fun b _ => hDm b)
    simp only [Finset.mem_univ, Set.iUnion_true] at this
    rw [this, hsplit, hD0]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by rw [hD])
  have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin r => 0 < (j : ℕ)), μ.real ((⋂ i, ⋂ (_ : i < j), (B i)ᶜ) ∩ B j)
      ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin r => 0 < (j : ℕ)), μ.real ((B (parent j))ᶜ ∩ B j) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj0 : 0 < (j : ℕ) := (Finset.mem_filter.1 hj).2
    apply measureReal_mono
    · intro x hx
      refine ⟨?_, hx.2⟩
      have := Set.mem_iInter.1 (Set.mem_iInter.1 hx.1 (parent j)) (hparent j hj0)
      exact this
    · exact measure_ne_top _ _
  have h3 : μ.real (B ⟨0, hr⟩) + ∑ j ∈ Finset.univ.filter (fun j : Fin r => 0 < (j : ℕ)), μ.real ((B (parent j))ᶜ ∩ B j)
      = ∑ j, μ.real (B j) - ∑ j ∈ Finset.univ.filter (fun j : Fin r => 0 < (j : ℕ)), μ.real (B (parent j) ∩ B j) := by
    rw [hsplit (fun j => μ.real (B j))]
    have : ∀ j, μ.real ((B (parent j))ᶜ ∩ B j) = μ.real (B j) - μ.real (B (parent j) ∩ B j) := by
      intro j
      have := measureReal_inter_add_sdiff (μ := μ) (s := B j) (hB (parent j))
      have e : (B (parent j))ᶜ ∩ B j = B j \ B (parent j) := by ext x; simp [and_comm]
      rw [e, Set.inter_comm (B (parent j))]
      linarith
    simp only [this, Finset.sum_sub_distrib]
    ring
  refine ⟨h1, ?_, ?_⟩
  · linarith
  · exact h3


end KallMayerSLP.Bonferroni

