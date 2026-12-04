-- Prove2me | solution 1 for GivenDegreeSeq.MeanPolytope.expected_degree_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:37:14.732271+00:00
-- url     : https://prove2.me/submissions/e1996806-e598-4834-ae47-39683cc6babc

import Mathlib
import Definitions.hex_07.hex_ed.Def_GivenDegreeSeq_MeanPolytope_Model

open MeasureTheory

/-- Singletons of graphs are measurable for Mathlib's σ-algebra on `SimpleGraph (Fin n)`. -/
lemma gds_measurableSet_singleton {n : ℕ} (G : SimpleGraph (Fin n)) :
    MeasurableSet ({G} : Set (SimpleGraph (Fin n))) :=
  ⟨{G.Adj}, measurableSet_singleton _, by
    ext H; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => SimpleGraph.ext h, fun h => h ▸ rfl⟩⟩

/-- The double product over `i < j` as a product over the pairs `p` with `p.1 < p.2`. -/
lemma gds_prod_pairs {n : ℕ} (F : Fin n → Fin n → ℝ) :
    ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), F i j =
      ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), F p.1 p.2 := by
  rw [Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
  exact Finset.prod_congr rfl fun i _ => by rw [Finset.prod_filter]

open Classical in
/-- Independent edges: the edge weights sum to one over all graphs. -/
lemma gds_sum_weights {n : ℕ} (q : Fin n → Fin n → ℝ) :
    ∑ G : SimpleGraph (Fin n), ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
      (if G.Adj i j then q i j else 1 - q i j) = 1 := by
  classical
  set s := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2) with hs
  simp_rw [gds_prod_pairs]
  have hone : ∏ p ∈ s, (q p.1 p.2 + (1 - q p.1 p.2)) = 1 := by simp
  rw [Finset.prod_add] at hone
  refine Eq.trans ?_ hone
  refine Finset.sum_nbij' (fun G => s.filter (fun p => G.Adj p.1 p.2))
    (fun t => SimpleGraph.fromRel (fun i j => (i, j) ∈ t)) ?_ ?_ ?_ ?_ ?_
  · intro G _; simp [Finset.mem_powerset]
  · intro t _; simp
  · intro G _
    ext i j
    simp only [SimpleGraph.fromRel_adj, Finset.mem_filter, hs, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, (⟨_, h⟩ | ⟨_, h⟩)⟩
      · exact h
      · exact G.adj_symm h
    · intro h
      refine ⟨G.ne_of_adj h, ?_⟩
      rcases lt_or_gt_of_ne (G.ne_of_adj h) with hij | hij
      · exact Or.inl ⟨hij, h⟩
      · exact Or.inr ⟨hij, G.adj_symm h⟩
  · intro t ht
    rw [Finset.mem_powerset] at ht
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨hp, _, (h | h)⟩
      · exact h
      · exfalso
        have h1 := (Finset.mem_filter.1 hp).2
        have h2 := (Finset.mem_filter.1 (ht h)).2
        exact lt_asymm h1 h2
    · intro h
      have hp := ht h
      exact ⟨hp, ne_of_lt (Finset.mem_filter.1 hp).2, Or.inl h⟩
  · intro G _
    rw [Finset.prod_ite]
    congr 1
    congr 1
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, hs, Finset.mem_univ, true_and]
    tauto

/-- Each independent-edge factor is nonnegative. -/
lemma gds_edgeProb_mem {n : ℕ} (β : Fin n → ℝ) (i j : Fin n) :
    0 ≤ GivenDegreeSeq.FixedPoint.edgeProb β i j ∧
      GivenDegreeSeq.FixedPoint.edgeProb β i j ≤ 1 := by
  unfold GivenDegreeSeq.FixedPoint.edgeProb
  have h := Real.exp_pos (β i + β j)
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]; linarith

open Classical in
lemma gds_weight_nonneg {n : ℕ} (β : Fin n → ℝ) (G : SimpleGraph (Fin n)) :
    0 ≤ ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
      (if G.Adj i j then GivenDegreeSeq.FixedPoint.edgeProb β i j
        else 1 - GivenDegreeSeq.FixedPoint.edgeProb β i j) :=
  Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by
    have := gds_edgeProb_mem β i j
    split_ifs <;> linarith

open Classical in
/-- Edge marginal: the total weight of graphs containing the pair `a < b` is `q a b`. -/
lemma gds_edge_marginal {n : ℕ} (q : Fin n → Fin n → ℝ) {a b : Fin n} (hab : a < b) :
    ∑ G : SimpleGraph (Fin n), (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
      (if G.Adj i j then q i j else 1 - q i j)) * (if G.Adj a b then 1 else 0) = q a b := by
  classical
  set q' : Fin n → Fin n → ℝ := fun i j => if i = a ∧ j = b then 1 else q i j with hq'
  set s := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2) with hs
  have hmem : (a, b) ∈ s := by simp [hs, hab]
  have key : ∀ G : SimpleGraph (Fin n),
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
        (if G.Adj i j then q i j else 1 - q i j)) * (if G.Adj a b then 1 else 0) =
      q a b * ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
        (if G.Adj i j then q' i j else 1 - q' i j) := by
    intro G
    simp_rw [gds_prod_pairs]
    rw [← Finset.mul_prod_erase s _ hmem, ← Finset.mul_prod_erase s _ hmem]
    have hrest : ∏ p ∈ s.erase (a, b), (if G.Adj p.1 p.2 then q p.1 p.2 else 1 - q p.1 p.2) =
        ∏ p ∈ s.erase (a, b), (if G.Adj p.1 p.2 then q' p.1 p.2 else 1 - q' p.1 p.2) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hne : ¬ (p.1 = a ∧ p.2 = b) := by
        rintro ⟨h1, h2⟩; exact (Finset.mem_erase.1 hp).1 (Prod.ext h1 h2)
      simp [hq', hne]
    rw [hrest]
    by_cases h : G.Adj a b <;> simp [h, hq']
  simp_rw [key, ← Finset.mul_sum, gds_sum_weights, mul_one]

instance gds_discrete {n : ℕ} : DiscreteMeasurableSpace (SimpleGraph (Fin n)) where
  forall_measurableSet S := by
    rw [← Set.biUnion_of_singleton S]
    exact S.toFinite.measurableSet_biUnion fun G _ => gds_measurableSet_singleton G

open Classical in
/-- The integral against `betaModel` is the weighted finite sum. -/
lemma gds_integral_betaModel {n : ℕ} (β : Fin n → ℝ) (f : SimpleGraph (Fin n) → ℝ) :
    ∫ G, f G ∂ GivenDegreeSeq.MeanPolytope.betaModel β =
      ∑ G, GivenDegreeSeq.MeanPolytope.graphWeight β G * f G := by
  rw [GivenDegreeSeq.MeanPolytope.betaModel, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun G _ => ?_
    have h0 : 0 ≤ GivenDegreeSeq.MeanPolytope.graphWeight β G := by
      unfold GivenDegreeSeq.MeanPolytope.graphWeight; convert gds_weight_nonneg β G
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal h0, smul_eq_mul]
  · intro G _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem solution {n : ℕ} :
    (∀ (x : Fin n → ℝ) (i : Fin n),
        ∫ G, GivenDegreeSeq.MeanPolytope.degSeq G i ∂ GivenDegreeSeq.MeanPolytope.betaModel x =
          GivenDegreeSeq.MeanPolytope.g x i) ∧
      GivenDegreeSeq.MeanPolytope.R n = Set.range (GivenDegreeSeq.MeanPolytope.g (n := n)) := by
  classical
  have h1 : ∀ (x : Fin n → ℝ) (i : Fin n),
      ∫ G, GivenDegreeSeq.MeanPolytope.degSeq G i ∂ GivenDegreeSeq.MeanPolytope.betaModel x =
        GivenDegreeSeq.MeanPolytope.g x i := by
    intro x i
    rw [gds_integral_betaModel]
    have hdeg : ∀ G : SimpleGraph (Fin n), GivenDegreeSeq.MeanPolytope.degSeq G i =
        ∑ j ∈ Finset.univ.erase i, (if G.Adj i j then (1 : ℝ) else 0) := by
      intro G
      rw [Finset.sum_erase _ (by simp), GivenDegreeSeq.MeanPolytope.degSeq]
      simp only [← SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.neighborFinset_eq_filter, Finset.sum_boole]
    simp_rw [hdeg, Finset.mul_sum]
    rw [Finset.sum_comm, GivenDegreeSeq.MeanPolytope.g]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    unfold GivenDegreeSeq.MeanPolytope.graphWeight
    rcases lt_or_gt_of_ne hji with h | h
    · simp_rw [SimpleGraph.adj_comm _ i j]
      rw [gds_edge_marginal _ h]
      unfold GivenDegreeSeq.FixedPoint.edgeProb
      rw [add_comm (x j)]
    · rw [gds_edge_marginal _ h]
      rfl
  refine ⟨h1, ?_⟩
  unfold GivenDegreeSeq.MeanPolytope.R
  congr 1
  funext x i
  exact h1 x i
