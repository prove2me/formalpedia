-- Prove2me | solution 1 for GirthFiltering.RandomFiltering.threshold_tail_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:20:26.835481+00:00
-- url     : https://prove2.me/submissions/e4102ecf-96ad-4490-9c2a-e099f47db247

import Theorems.hex_b5.hex_c6.Thm_GirthFiltering_RandomFiltering_edgeList_bridge
import Theorems.hex_90.hex_c6.Thm_GirthFiltering_RandomFiltering_list_cycle_witness_family
open scoped ENNReal
open MeasureTheory ProbabilityTheory GirthFiltering.RandomFiltering

namespace TTBound

lemma exp_Iic (r t : ℝ) (hr : 0 < r) (ht : 0 ≤ t) :
    expMeasure r (Set.Iic t) = ENNReal.ofReal (1 - Real.exp (-(r * t))) := by
  rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
  have := lintegral_exponentialPDF_eq_antiDeriv hr t
  rw [if_pos ht] at this
  exact this

lemma exp_Ici (r t : ℝ) (hr : 0 < r) (ht : 0 ≤ t) :
    expMeasure r (Set.Ici t) = ENNReal.ofReal (Real.exp (-(r * t))) := by
  haveI := isProbabilityMeasure_expMeasure hr
  have hsing : expMeasure r {t} = 0 := by
    have hac : expMeasure r ≪ volume := withDensity_absolutelyContinuous _ _
    exact hac (Real.volume_singleton)
  have he0 : 0 ≤ Real.exp (-(r*t)) := (Real.exp_pos _).le
  have he1 : Real.exp (-(r*t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hIoi : expMeasure r (Set.Ioi t) = ENNReal.ofReal (Real.exp (-(r*t))) := by
    rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, exp_Iic r t hr ht,
      ENNReal.ofReal_sub _ he0, ENNReal.ofReal_one]
    exact ENNReal.sub_sub_cancel ENNReal.one_ne_top (by simpa using he1)
  apply le_antisymm
  · calc expMeasure r (Set.Ici t) ≤ expMeasure r (Set.Ioi t ∪ {t}) := by
          apply measure_mono
          intro x hx
          rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with h | h
          · right; exact h.symm
          · left; exact h
      _ ≤ expMeasure r (Set.Ioi t) + expMeasure r {t} := measure_union_le _ _
      _ = _ := by rw [hsing, add_zero, hIoi]
  · rw [← hIoi]; exact measure_mono Set.Ioi_subset_Ici_self

lemma isProb (G : WeightedGraph) (hW : PositiveWeights G) :
    IsProbabilityMeasure (labelLaw G) := by
  unfold labelLaw
  haveI : ∀ e, IsProbabilityMeasure (expMeasure (G.weight e)) :=
    fun e => isProbabilityMeasure_expMeasure (hW e)
  infer_instance

lemma box_prob (G : WeightedGraph) (hW : PositiveWeights G) (S : Finset (Fin G.q))
    (t : ℝ) (ht : 0 ≤ t) :
    labelLaw G {X | ∀ e ∈ S, t ≤ X e} =
      ENNReal.ofReal (Real.exp (-(t * ∑ e ∈ S, G.weight e))) := by
  haveI : ∀ e, IsProbabilityMeasure (expMeasure (G.weight e)) :=
    fun e => isProbabilityMeasure_expMeasure (hW e)
  have hset : {X : Fin G.q → ℝ | ∀ e ∈ S, t ≤ X e} =
      Set.pi Set.univ (fun e => if e ∈ S then Set.Ici t else Set.univ) := by
    ext X
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h e
      split_ifs with he
      · exact h e he
      · trivial
    · intro h e he
      have := h e
      rw [if_pos he] at this
      exact this
  unfold labelLaw
  rw [hset, Measure.pi_pi]
  rw [← Finset.prod_subset (Finset.subset_univ S) (fun e _ he => by simp [he])]
  rw [Finset.prod_congr rfl (fun e he => by rw [if_pos he, exp_Ici _ _ (hW e) ht])]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 2
  exact Finset.sum_congr rfl (fun e _ => by ring)

lemma cycle_length_le (G : WeightedGraph) (C : Cycle G) : C.length ≤ G.n := by
  simpa using Fintype.card_le_of_injective C.vertex C.vertices_distinct

instance cycle_finite (G : WeightedGraph) : Finite (Cycle G) := by
  let f : Cycle G → Σ l : Fin (G.n + 1), (Fin l.val → Fin G.n) × (Fin l.val → Fin G.q) :=
    fun C => ⟨⟨C.length, Nat.lt_succ_of_le (cycle_length_le G C)⟩, (C.vertex, C.edge)⟩
  refine Finite.of_injective f ?_
  intro C D h
  cases C
  cases D
  simp only [f, Sigma.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp only [heq_eq_eq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- The record list of `G` with zero labels. -/
def recs (G : WeightedGraph) : List ActiveEdge := edgeList G (fun _ => 0)

lemma recs_length (G : WeightedGraph) : (recs G).length = G.q := by
  simp [recs, edgeList]

lemma recs_get (G : WeightedGraph) (i : Fin (recs G).length) :
    (recs G).get i = ⟨(i.cast (recs_length G)).val, (G.tail (i.cast (recs_length G))).val,
      (G.head (i.cast (recs_length G))).val, G.weight (i.cast (recs_length G)), 0⟩ := by
  rcases i with ⟨i, hi⟩
  simp only [recs, edgeList, List.get_eq_getElem, List.getElem_ofFn]
  rfl

/-- Graph cycle to list cycle with the same edges. -/
def toList (G : WeightedGraph) (C : Cycle G) : ListCycle (recs G) where
  length := C.length
  positive := C.positive
  vertex := fun i => (C.vertex i).val
  edge := fun i => (C.edge i).cast (recs_length G).symm
  vertices_distinct := fun a b h => C.vertices_distinct (Fin.ext h)
  edges_distinct := fun a b h => C.edges_distinct (by
    ext; have := congrArg Fin.val h; simpa using this)
  incident := by
    intro i
    rw [recs_get]
    have h := C.incident i
    dsimp only at h
    unfold ActiveEdge.Joins
    simp only [Fin.cast_cast, Fin.cast_eq_self]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
    · exact Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩

lemma ofList_aux (G : WeightedGraph) (C : ListCycle (recs G)) (i : Fin C.length) :
    ((G.tail ((C.edge i).cast (recs_length G))).val = C.vertex i ∧
      (G.head ((C.edge i).cast (recs_length G))).val =
        C.vertex ⟨(i.val + 1) % C.length, Nat.mod_lt _ C.positive⟩) ∨
    ((G.head ((C.edge i).cast (recs_length G))).val = C.vertex i ∧
      (G.tail ((C.edge i).cast (recs_length G))).val =
        C.vertex ⟨(i.val + 1) % C.length, Nat.mod_lt _ C.positive⟩) := by
  have h := C.incident i
  rw [recs_get] at h
  exact h

lemma ofList_bound (G : WeightedGraph) (C : ListCycle (recs G)) (i : Fin C.length) :
    C.vertex i < G.n := by
  rcases ofList_aux G C i with ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [← h1]; exact (G.tail _).isLt
  · rw [← h1]; exact (G.head _).isLt

/-- List cycle to graph cycle with the same edges. -/
def ofList (G : WeightedGraph) (C : ListCycle (recs G)) : Cycle G where
  length := C.length
  positive := C.positive
  vertex := fun i => ⟨C.vertex i, ofList_bound G C i⟩
  edge := fun i => (C.edge i).cast (recs_length G)
  vertices_distinct := fun a b h => C.vertices_distinct (congrArg Fin.val h)
  edges_distinct := fun a b h => C.edges_distinct (by
    ext; have := congrArg Fin.val h; simpa using this)
  incident := by
    intro i
    dsimp only
    rcases ofList_aux G C i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
    · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩

lemma ofList_weight (G : WeightedGraph) (C : ListCycle (recs G)) :
    cycleWeight (ofList G C) = listWeight (cycleEdges C) := by
  unfold cycleWeight listWeight cycleEdges
  rw [List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp, recs_get]
  rfl

lemma listVertices_card (G : WeightedGraph) : (listVertices (recs G)).card ≤ G.n := by
  have hsub : listVertices (recs G) ⊆ Finset.range G.n := by
    intro x hx
    unfold listVertices at hx
    rw [List.mem_toFinset, List.mem_append, List.mem_map, List.mem_map] at hx
    rw [Finset.mem_range]
    rcases hx with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · obtain ⟨i, rfl⟩ := List.get_of_mem he
      rw [recs_get]; exact (G.tail _).isLt
    · obtain ⟨i, rfl⟩ := List.get_of_mem he
      rw [recs_get]; exact (G.head _).isLt
  simpa using Finset.card_le_card hsub

end TTBound

open TTBound

theorem solution (G : WeightedGraph)
    (hU : VehicleRoutingSurvey.Routing.Undirected G) (hW : PositiveWeights G) :
    ((¬ HasCycle G) →
      (∀ X : Fin G.q → ℝ,
        criticalThreshold G (fun e => (X e : EReal)) = ⊥) ∧
      ∀ t : ℝ, labelLaw G {X | (t : EReal) ≤
        criticalThreshold G (fun e => (X e : EReal))} = 0) ∧
    (HasCycle G → 0 < girth G ∧ girth G < ⊤ ∧
      ∀ t : ℝ,
        (0 ≤ t → ENNReal.ofReal (Real.exp (-t * (girth G).toReal)) ≤
          labelLaw G {X | (t : EReal) ≤
            criticalThreshold G (fun e => (X e : EReal))}) ∧
        labelLaw G {X | (t : EReal) ≤
            criticalThreshold G (fun e => (X e : EReal))} ≤
          ENNReal.ofReal (2 * (G.q : ℝ) * (G.n : ℝ) * (2 * (G.q : ℝ) + 1) *
            Real.exp (-t * (girth G).toReal))) := by
  classical
  obtain ⟨-, hbr2, -, -⟩ := edgeList_bridge G
  haveI := isProb G hW
  refine ⟨fun hno => ?_, fun hcyc => ?_⟩
  · have hE : IsEmpty (Cycle G) := not_nonempty_iff.mp hno
    have hbot : ∀ X : Fin G.q → ℝ, criticalThreshold G (fun e => (X e : EReal)) = ⊥ := by
      intro X; unfold criticalThreshold; exact iSup_of_empty _
    refine ⟨hbot, fun t => ?_⟩
    have : {X : Fin G.q → ℝ | (t : EReal) ≤ criticalThreshold G (fun e => (X e : EReal))} = ∅ := by
      ext X
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, hbot X, not_le]
      exact EReal.bot_lt_coe t
    rw [this, measure_empty]
  · haveI : Nonempty (Cycle G) := hcyc
    obtain ⟨C0, hC0⟩ :=
      exists_eq_ciInf_of_finite (f := fun C : Cycle G => ENNReal.ofReal (cycleWeight C))
    have hgirth_eq : girth G = ENNReal.ofReal (cycleWeight C0) := by
      rw [hC0]; rfl
    set S0 : Finset (Fin G.q) := Finset.univ.image C0.edge with hS0
    have hcw : cycleWeight C0 = ∑ e ∈ S0, G.weight e := by
      rw [hS0, Finset.sum_image (fun i _ j _ h => C0.edges_distinct h)]
      rfl
    have hcwpos : 0 < cycleWeight C0 := by
      unfold cycleWeight
      exact Finset.sum_pos (fun i _ => hW _) ⟨⟨0, C0.positive⟩, Finset.mem_univ _⟩
    have hgR : (girth G).toReal = cycleWeight C0 := by
      rw [hgirth_eq, ENNReal.toReal_ofReal hcwpos.le]
    have hgpos : 0 < (girth G).toReal := hgR ▸ hcwpos
    have hq1 : (1:ℝ) ≤ G.q := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => by
        have := (C0.edge ⟨0, C0.positive⟩).isLt; omega)
    have hn1 : (1:ℝ) ≤ G.n := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => by
        have := (C0.vertex ⟨0, C0.positive⟩).isLt; omega)
    refine ⟨by rw [hgirth_eq]; exact ENNReal.ofReal_pos.mpr hcwpos,
      by rw [hgirth_eq]; exact ENNReal.ofReal_lt_top, fun t => ⟨fun ht => ?_, ?_⟩⟩
    · have hlow : {X : Fin G.q → ℝ | ∀ e ∈ S0, t ≤ X e} ⊆
          {X | (t : EReal) ≤ criticalThreshold G (fun e => (X e : EReal))} := by
        intro X hX
        simp only [Set.mem_setOf_eq] at hX ⊢
        rw [hbr2]
        exact ⟨C0, fun i => EReal.coe_le_coe_iff.mpr
          (hX _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩
      calc ENNReal.ofReal (Real.exp (-t * (girth G).toReal))
          = labelLaw G {X | ∀ e ∈ S0, t ≤ X e} := by
            rw [box_prob G hW S0 t ht, hgR, hcw, neg_mul]
        _ ≤ _ := measure_mono hlow
    · rcases lt_or_ge t 0 with ht | ht
      · calc labelLaw G _ ≤ 1 := prob_le_one
          _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
          _ ≤ _ := by
            apply ENNReal.ofReal_le_ofReal
            have h1 : 1 ≤ Real.exp (-t * (girth G).toReal) := Real.one_le_exp (by nlinarith)
            have h2 : 1 ≤ 2 * (G.q:ℝ) * G.n * (2 * G.q + 1) := by
              have : (1:ℝ) ≤ (G.q:ℝ) * G.n := by nlinarith
              nlinarith
            nlinarith
      · have hpos : ∀ e ∈ recs G, 0 < e.weight := by
          intro e he
          obtain ⟨i, rfl⟩ := List.get_of_mem he
          rw [recs_get]; exact hW _
        have hgL : ∀ C : ListCycle (recs G), (girth G).toReal ≤ listWeight (cycleEdges C) := by
          intro C
          rw [hgR, ← ofList_weight]
          have h1 : ENNReal.ofReal (cycleWeight C0) ≤ ENNReal.ofReal (cycleWeight (ofList G C)) := by
            rw [← hgirth_eq]; exact iInf_le _ _
          have h2 : 0 < cycleWeight (ofList G C) := by
            unfold cycleWeight
            exact Finset.sum_pos (fun i _ => hW _)
              ⟨⟨0, (ofList G C).positive⟩, Finset.mem_univ _⟩
          exact (ENNReal.ofReal_le_ofReal_iff h2.le).mp h1
        obtain ⟨K, hKcard, hKw, hKhit⟩ :=
          list_cycle_witness_family (recs G) hpos _ hgpos hgL
        let o : Fin (recs G).length → Fin G.q := fun i => i.cast (recs_length G)
        have ho_inj : Function.Injective o := fun a b h => by
          ext; have := congrArg Fin.val h; simpa [o] using this
        have ho_w : ∀ i, G.weight (o i) = ((recs G).get i).weight := fun i => by
          rw [recs_get]
        let B : Finset (Fin (recs G).length) → Set (Fin G.q → ℝ) :=
          fun S => {X | ∀ e ∈ S.image o, t ≤ X e}
        have hsub : {X | (t:EReal) ≤ criticalThreshold G (fun e => (X e : EReal))} ⊆
            ⋃ S ∈ K, B S := by
          intro X hX
          simp only [Set.mem_setOf_eq] at hX
          obtain ⟨C, hC⟩ := (hbr2 _ t).mp hX
          obtain ⟨S, hSK, hS⟩ := hKhit (toList G C)
          simp only [Set.mem_iUnion]
          refine ⟨S, hSK, ?_⟩
          intro e he
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
          obtain ⟨j, hj⟩ := hS i hi
          have hoi : o i = C.edge j := by
            rw [← hj]; ext; simp [o, toList]
          rw [hoi]
          exact EReal.coe_le_coe_iff.mp (hC j)
        have hB : ∀ S ∈ K, labelLaw G (B S) ≤
            ENNReal.ofReal (Real.exp (-t * (girth G).toReal)) := by
          intro S hS
          rw [show labelLaw G (B S) = _ from box_prob G hW (S.image o) t ht]
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          rw [Finset.sum_image (fun i _ j _ h => ho_inj h)]
          have : (girth G).toReal ≤ ∑ i ∈ S, G.weight (o i) := by
            simp only [ho_w]
            simpa using hKw S hS
          nlinarith
        have hcard : (K.card : ℝ) ≤ 2 * (G.q : ℝ) * (G.n : ℝ) * (2 * (G.q : ℝ) + 1) := by
          have hV : ((listVertices (recs G)).card : ℝ) ≤ G.n := by
            exact_mod_cast listVertices_card G
          have hl : (((recs G).length : ℕ) : ℝ) = G.q := by exact_mod_cast recs_length G
          rw [hl] at hKcard
          refine le_trans hKcard ?_
          have h0 : (0:ℝ) ≤ 2 * (G.q:ℝ) := by positivity
          have h3 : (0:ℝ) ≤ 2 * (G.q:ℝ) + 1 := by positivity
          gcongr
        calc labelLaw G _ ≤ labelLaw G (⋃ S ∈ K, B S) := measure_mono hsub
          _ ≤ ∑ S ∈ K, labelLaw G (B S) := measure_biUnion_finset_le K B
          _ ≤ ∑ S ∈ K, ENNReal.ofReal (Real.exp (-t * (girth G).toReal)) :=
              Finset.sum_le_sum hB
          _ = ENNReal.ofReal (K.card * Real.exp (-t * (girth G).toReal)) := by
              rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_natCast]
          _ ≤ _ := by
              apply ENNReal.ofReal_le_ofReal
              exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
