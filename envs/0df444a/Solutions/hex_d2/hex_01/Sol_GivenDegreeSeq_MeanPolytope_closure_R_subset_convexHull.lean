-- Prove2me | solution 1 for GivenDegreeSeq.MeanPolytope.closure_R_subset_convexHull
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:07:43.51114+00:00
-- url     : https://prove2.me/submissions/933b8478-59e6-436f-b933-d8d0c2df8017

import Mathlib
import Definitions.hex_07.hex_ed.Def_GivenDegreeSeq_MeanPolytope_Model

open MeasureTheory

instance gds_measurableSingletonClass {n : ℕ} :
    MeasurableSingletonClass (SimpleGraph (Fin n)) :=
  ⟨fun G => ⟨{G.Adj}, measurableSet_singleton _, by
    ext H; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => SimpleGraph.ext h, fun h => h ▸ rfl⟩⟩⟩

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
lemma gds_graphWeight_sum {n : ℕ} (β : Fin n → ℝ) :
    ∑ G : SimpleGraph (Fin n), GivenDegreeSeq.MeanPolytope.graphWeight β G = 1 := by
  unfold GivenDegreeSeq.MeanPolytope.graphWeight
  exact gds_sum_weights _

lemma gds_R_subset {n : ℕ} :
    GivenDegreeSeq.MeanPolytope.R n ⊆ convexHull ℝ (GivenDegreeSeq.MeanPolytope.D n) := by
  classical
  rintro _ ⟨β, rfl⟩
  have hw : ∀ G, 0 ≤ GivenDegreeSeq.MeanPolytope.graphWeight β G := fun G => by
    unfold GivenDegreeSeq.MeanPolytope.graphWeight; exact gds_weight_nonneg β G
  have hy : (fun i => ∫ G, GivenDegreeSeq.MeanPolytope.degSeq G i
      ∂ GivenDegreeSeq.MeanPolytope.betaModel β) =
      ∑ G, GivenDegreeSeq.MeanPolytope.graphWeight β G • GivenDegreeSeq.MeanPolytope.degSeq G := by
    funext i
    rw [GivenDegreeSeq.MeanPolytope.betaModel, integral_finsetSum_measure]
    · simp only [integral_smul_measure, integral_dirac, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ENNReal.toReal_ofReal (hw _)]
    · intro G _
      exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  change (fun i => _) ∈ _
  rw [hy]
  refine (convex_convexHull ℝ _).sum_mem (fun G _ => hw G) (gds_graphWeight_sum β) ?_
  intro G _
  exact subset_convexHull ℝ _ ⟨G, rfl⟩

theorem solution (n : ℕ) :
    closure (GivenDegreeSeq.MeanPolytope.R n) ⊆
      convexHull ℝ (GivenDegreeSeq.MeanPolytope.D n) := by
  have hfin : (GivenDegreeSeq.MeanPolytope.D n).Finite := by
    have : GivenDegreeSeq.MeanPolytope.D n =
        Set.range (GivenDegreeSeq.MeanPolytope.degSeq (n := n)) := by
      ext y; simp [GivenDegreeSeq.MeanPolytope.D, eq_comm]
    rw [this]; exact Set.finite_range _
  exact closure_minimal gds_R_subset (hfin.isCompact_convexHull ℝ).isClosed
