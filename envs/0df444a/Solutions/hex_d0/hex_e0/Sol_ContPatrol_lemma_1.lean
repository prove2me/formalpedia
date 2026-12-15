-- Prove2me | solution 1 for ContPatrol.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:55:31.927835+00:00
-- url     : https://prove2.me/submissions/c6516200-9754-454e-978a-c627439799fa

import Mathlib
import Definitions.hex_40.hex_2d.Def_ContPatrol_MetricGraph_IsNetwork
import Definitions.hex_76.hex_8f.Def_ContPatrol_MetricGraph_lowerValue
import Definitions.hex_8e.hex_50.Def_ContPatrol_MetricGraph_uniformAttack

open MeasureTheory Set ContPatrol ContPatrol.MetricGraph

namespace L1Aux

variable {V E : Type}

lemma walkLen_nonneg (G : MetricGraph V E) (ds : List (E × Bool)) : 0 ≤ G.walkLen ds := by
  unfold MetricGraph.walkLen
  apply List.sum_nonneg
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨d, -, rfl⟩ := hx
  exact (G.len_pos d.1).le

lemma vdist_nonneg (G : MetricGraph V E) (u w : V) : 0 ≤ G.vdist u w := by
  unfold MetricGraph.vdist
  apply Real.sInf_nonneg
  rintro r ⟨ds, -, rfl⟩
  exact walkLen_nonneg G ds

lemma vdist_self_le (G : MetricGraph V E) (u : V) : G.vdist u u ≤ 0 := by
  unfold MetricGraph.vdist
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨ds, -, rfl⟩
    exact walkLen_nonneg G ds
  · exact ⟨[], rfl, by simp [MetricGraph.walkLen]⟩

lemma ends_nonneg (G : MetricGraph V E) (p : G.Point) : ∀ a ∈ G.ends p, 0 ≤ a.2 := by
  rcases p with v | ⟨e, s⟩
  · simp [MetricGraph.ends]
  · simp only [MetricGraph.ends, List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl)
    · exact s.2.1.le
    · simp only; linarith [s.2.2]

lemma distSet_bdd (G : MetricGraph V E) (p q : G.Point) :
    BddBelow ({r | ∃ a ∈ G.ends p, ∃ b ∈ G.ends q, r = a.2 + G.vdist a.1 b.1 + b.2} ∪
    {r | ∃ (e : E) (s t : Set.Ioo (0 : ℝ) (G.len e)),
      p = Sum.inr ⟨e, s⟩ ∧ q = Sum.inr ⟨e, t⟩ ∧ r = |(s : ℝ) - t|}) := by
  refine ⟨0, ?_⟩
  rintro r (⟨a, ha, b, hb, rfl⟩ | ⟨e, s, t, -, -, rfl⟩)
  · have := ends_nonneg G p a ha
    have := ends_nonneg G q b hb
    have := vdist_nonneg G a.1 b.1
    linarith
  · exact abs_nonneg _

lemma dist_self_inl_le (G : MetricGraph V E) (v : V) :
    G.dist (Sum.inl v) (Sum.inl v) ≤ 0 := by
  unfold MetricGraph.dist
  refine (csInf_le (distSet_bdd G _ _) (Or.inl ⟨(v, 0), by simp [MetricGraph.ends],
    (v, 0), by simp [MetricGraph.ends], rfl⟩)).trans ?_
  have := vdist_self_le G v
  simp only
  linarith

lemma dist_nonneg' (G : MetricGraph V E) (p q : G.Point) : 0 ≤ G.dist p q := by
  unfold MetricGraph.dist
  apply Real.sInf_nonneg
  rintro r (⟨a, ha, b, hb, rfl⟩ | ⟨e, s, t, -, -, rfl⟩)
  · have := ends_nonneg G p a ha
    have := ends_nonneg G q b hb
    have := vdist_nonneg G a.1 b.1
    linarith
  · exact abs_nonneg _

lemma inr_inj {G : MetricGraph V E} {e e' : E} {s : Set.Ioo (0:ℝ) (G.len e)}
    {s' : Set.Ioo (0:ℝ) (G.len e')}
    (h : (Sum.inr ⟨e, s⟩ : G.Point) = Sum.inr ⟨e', s'⟩) : e = e' ∧ (s : ℝ) = s' := by
  have h1 := Sum.inr.inj h
  rw [Sigma.mk.inj_iff] at h1
  obtain ⟨rfl, h2⟩ := h1
  exact ⟨rfl, by rw [eq_of_heq h2]⟩

/-- On the same edge, close offsets have distance at least the offset difference. -/
lemma dist_same_edge_ge (G : MetricGraph V E) (e : E) (s t : Set.Ioo (0:ℝ) (G.len e))
    (hst : |(s:ℝ) - t| ≤ G.len e / 2) :
    |(s:ℝ) - t| ≤ G.dist (Sum.inr ⟨e, s⟩) (Sum.inr ⟨e, t⟩) := by
  unfold MetricGraph.dist
  refine le_csInf ⟨_, Or.inr ⟨e, s, t, rfl, rfl, rfl⟩⟩ ?_
  have hs := s.2; have ht := t.2
  rintro r (⟨a, ha, b, hb, rfl⟩ | ⟨e', s', t', h1, h2, rfl⟩)
  · simp only [MetricGraph.ends, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    have hv := vdist_nonneg G a.1 b.1
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp only <;>
      rcases abs_cases ((s:ℝ) - t) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at hst ⊢ <;>
      nlinarith [hs.1, hs.2, ht.1, ht.2]
  · obtain ⟨rfl, h1⟩ := inr_inj h1
    obtain ⟨-, h2⟩ := inr_inj h2
    rw [h1, h2]

/-- A point at distance less than `ε ≤ min(s0, λ−s0)` from the point at offset `s0` on `e`
lies on `e` at offset within `ε`. -/
lemma near_edge (G : MetricGraph V E) (e : E) (s0 : Set.Ioo (0:ℝ) (G.len e)) (q : G.Point)
    (ε : ℝ) (hε1 : ε ≤ s0) (hε2 : ε ≤ G.len e - s0) (h : G.dist (Sum.inr ⟨e, s0⟩) q < ε) :
    ∃ t : Set.Ioo (0:ℝ) (G.len e), q = Sum.inr ⟨e, t⟩ ∧ |(s0:ℝ) - t| < ε := by
  unfold MetricGraph.dist at h
  have hne : ({r | ∃ a ∈ G.ends (Sum.inr ⟨e, s0⟩), ∃ b ∈ G.ends q,
      r = a.2 + G.vdist a.1 b.1 + b.2} ∪
      {r | ∃ (e' : E) (s t : Set.Ioo (0 : ℝ) (G.len e')),
        (Sum.inr ⟨e, s0⟩ : G.Point) = Sum.inr ⟨e', s⟩ ∧ q = Sum.inr ⟨e', t⟩ ∧
          r = |(s : ℝ) - t|}).Nonempty := by
    obtain ⟨b, hb⟩ : ∃ b, b ∈ G.ends q := by
      rcases q with v | ⟨e', s'⟩
      · exact ⟨_, List.mem_cons_self⟩
      · exact ⟨_, List.mem_cons_self⟩
    exact ⟨_, Or.inl ⟨(G.src e, (s0:ℝ)), by simp [MetricGraph.ends], b, hb, rfl⟩⟩
  obtain ⟨r, hr, hrε⟩ := exists_lt_of_csInf_lt hne h
  rcases hr with ⟨a, ha, b, hb, rfl⟩ | ⟨e', s', t', h1, h2, rfl⟩
  · exfalso
    have hb0 := ends_nonneg G q b hb
    have hv := vdist_nonneg G a.1 b.1
    simp only [MetricGraph.ends, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp only at hrε <;> linarith
  · obtain ⟨rfl, h1⟩ := inr_inj h1
    exact ⟨t', h2, by rw [h1]; exact hrε⟩


lemma memb_inr {α β : Type} [MeasurableSpace α] [MeasurableSpace β] :
    MeasurableEmbedding (Sum.inr : β → α ⊕ β) where
  injective := Sum.inr_injective
  measurable := measurable_inr
  measurableSet_image' := fun _ hs => hs.inr_image

lemma memb_sigmaMk {ι : Type} [DecidableEq ι] {β : ι → Type} [∀ i, MeasurableSpace (β i)]
    (i : ι) : MeasurableEmbedding (Sigma.mk (β := β) i) where
  injective := sigma_mk_injective
  measurable := fun s hs => (MeasurableSpace.measurableSet_iInf.1 hs i)
  measurableSet_image' := by
    intro s hs
    refine MeasurableSpace.measurableSet_iInf.2 fun j => ?_
    show MeasurableSet (Sigma.mk j ⁻¹' (Sigma.mk i '' s))
    by_cases hj : j = i
    · subst hj
      rw [sigma_mk_injective.preimage_image]; exact hs
    · have : Sigma.mk (β := β) j ⁻¹' (Sigma.mk i '' s) = ∅ := by
        ext x; simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
        rintro ⟨y, -, hy⟩
        exact hj (congrArg Sigma.fst hy).symm
      rw [this]; exact MeasurableSet.empty

variable [Fintype E] [DecidableEq E]

omit [Fintype E] in
lemma memb_edge (G : MetricGraph V E) (e : E) :
    MeasurableEmbedding (β := G.Point)
      (fun s : Set.Ioo (0:ℝ) (G.len e) => (Sum.inr ⟨e, s⟩ : G.Point)) := by
  let _ : MeasurableSpace V := ⊤
  exact (memb_inr (α := V)).comp (memb_sigmaMk (β := fun e : E => Set.Ioo (0:ℝ) (G.len e)) e)

lemma lam_apply (G : MetricGraph V E) (Y : Set G.Point) :
    G.lengthMeasure Y = ∑ e, volume (Subtype.val '' {s : Set.Ioo (0:ℝ) (G.len e) |
      (Sum.inr ⟨e, s⟩ : G.Point) ∈ Y}) := by
  unfold MetricGraph.lengthMeasure
  rw [Measure.sum_apply_of_countable, tsum_fintype]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [(memb_edge G e).map_apply, (MeasurableEmbedding.subtype_coe measurableSet_Ioo).comap_apply]
  rfl

lemma lam_univ (G : MetricGraph V E) :
    G.lengthMeasure Set.univ = ENNReal.ofReal G.totalLength := by
  rw [lam_apply, MetricGraph.totalLength, ENNReal.ofReal_sum_of_nonneg
    (fun e _ => (G.len_pos e).le)]
  refine Finset.sum_congr rfl fun e _ => ?_
  calc _ = volume (Set.Ioo 0 (G.len e)) := by
        congr 1; ext x; simp only [mem_image, mem_setOf_eq, Subtype.exists, exists_and_right,
          exists_eq_right, mem_Ioo]
        exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, trivial⟩⟩
    _ = _ := by rw [Real.volume_Ioo, sub_zero]


/-- The two half-edge windows. -/
def win (G : MetricGraph V E) (e : E) (b : Bool) : Set ℝ :=
  if b then Set.Ioo 0 (G.len e / 2) else Set.Ioo (G.len e / 2) (G.len e)

/-- Times in `[M, M+α]` at which the patrol is on edge `e` within window `b`. -/
def T (G : MetricGraph V E) (S : ℝ → G.Point) (M α : ℝ) (e : E) (b : Bool) : Set ℝ :=
  {t | t ∈ Set.Icc M (M + α) ∧ ∃ s : Set.Ioo (0:ℝ) (G.len e),
    S t = Sum.inr ⟨e, s⟩ ∧ (s : ℝ) ∈ win G e b}

/-- The offset of the patrol along edge `e`. -/
noncomputable def off (G : MetricGraph V E) (S : ℝ → G.Point) (e : E) (t : ℝ) : ℝ :=
  match S t with
  | Sum.inl _ => 0
  | Sum.inr p => if p.1 = e then (p.2 : ℝ) else 0

omit [Fintype E] in
lemma off_eq (G : MetricGraph V E) (S : ℝ → G.Point) (e : E) (t : ℝ)
    (s : Set.Ioo (0:ℝ) (G.len e)) (h : S t = Sum.inr ⟨e, s⟩) : off G S e t = s := by
  unfold off; rw [h]; simp

omit [Fintype E] [DecidableEq E] in
lemma win_close (G : MetricGraph V E) (e : E) (b : Bool) (x y : ℝ) (hx : x ∈ win G e b)
    (hy : y ∈ win G e b) : |x - y| ≤ G.len e / 2 := by
  cases b <;> simp only [win, Bool.false_eq_true, ↓reduceIte, mem_Ioo] at hx hy <;>
    rw [abs_le] <;> constructor <;> linarith

omit [Fintype E] in
lemma T_lip (G : MetricGraph V E) (S : ℝ → G.Point) (hS : G.IsPatrol S) (M α : ℝ) (hM : 0 ≤ M)
    (e : E) (b : Bool) : LipschitzOnWith 1 (off G S e) (T G S M α e b) := by
  apply LipschitzOnWith.of_dist_le_mul
  rintro t ⟨ht, s, hs, hsw⟩ t' ⟨ht', s', hs', hsw'⟩
  rw [off_eq G S e t s hs, off_eq G S e t' s' hs', Real.dist_eq, Real.dist_eq]
  simp only [NNReal.coe_one, one_mul]
  have h1 := dist_same_edge_ge G e s s' (win_close G e b _ _ hsw hsw')
  have h2 := hS t t' (hM.trans ht.1) (hM.trans ht'.1)
  rw [hs, hs'] at h2
  linarith

omit [Fintype E] in
lemma T_relopen (G : MetricGraph V E) (S : ℝ → G.Point) (hS : G.IsPatrol S) (M α : ℝ)
    (hM : 0 ≤ M) (e : E) (b : Bool) (t0 : ℝ) (ht0 : t0 ∈ T G S M α e b) :
    ∃ ε > 0, ∀ t ∈ Set.Icc M (M + α), |t - t0| < ε → t ∈ T G S M α e b := by
  obtain ⟨hI0, s0, hs0, hw0⟩ := ht0
  have hs := s0.2
  have key : ∀ ε : ℝ, ε ≤ (s0:ℝ) → ε ≤ G.len e - s0 → ∀ t ∈ Set.Icc M (M + α), |t - t0| < ε →
      ∃ t1 : Set.Ioo (0:ℝ) (G.len e), S t = Sum.inr ⟨e, t1⟩ ∧ |(s0:ℝ) - t1| < ε := by
    intro ε h1 h2 t ht htt
    have hd := hS t0 t (hM.trans hI0.1) (hM.trans ht.1)
    rw [hs0, abs_sub_comm] at hd
    exact near_edge G e s0 (S t) ε h1 h2 (lt_of_le_of_lt hd htt)
  cases b
  · simp only [win, Bool.false_eq_true, ↓reduceIte, mem_Ioo] at hw0
    refine ⟨min ((s0:ℝ) - G.len e / 2) (G.len e - s0), lt_min (by linarith) (by linarith), ?_⟩
    intro t ht htt
    have m1 := min_le_left ((s0:ℝ) - G.len e / 2) (G.len e - s0)
    have m2 := min_le_right ((s0:ℝ) - G.len e / 2) (G.len e - s0)
    have := G.len_pos e
    obtain ⟨t1, h1, h2⟩ := key _ (by linarith) m2 t ht htt
    refine ⟨ht, t1, h1, ?_⟩
    simp only [win, Bool.false_eq_true, ↓reduceIte, mem_Ioo]
    rw [abs_lt] at h2
    constructor <;> linarith
  · simp only [win, ↓reduceIte, mem_Ioo] at hw0
    refine ⟨min (s0:ℝ) (G.len e / 2 - s0), lt_min (by linarith) (by linarith), ?_⟩
    intro t ht htt
    have m1 := min_le_left (s0:ℝ) (G.len e / 2 - s0)
    have m2 := min_le_right (s0:ℝ) (G.len e / 2 - s0)
    have := G.len_pos e
    obtain ⟨t1, h1, h2⟩ := key _ m1 (by linarith) t ht htt
    refine ⟨ht, t1, h1, ?_⟩
    simp only [win, ↓reduceIte, mem_Ioo]
    rw [abs_lt] at h2
    constructor <;> linarith

omit [Fintype E] in
lemma T_meas (G : MetricGraph V E) (S : ℝ → G.Point) (hS : G.IsPatrol S) (M α : ℝ)
    (hM : 0 ≤ M) (e : E) (b : Bool) : MeasurableSet (T G S M α e b) := by
  set U : Set ℝ := ⋃ (p : {p : ℝ × ℝ // p.1 ∈ T G S M α e b ∧ 0 < p.2 ∧
      ∀ t ∈ Set.Icc M (M + α), |t - p.1| < p.2 → t ∈ T G S M α e b}),
      Metric.ball p.1.1 p.1.2 with hU
  have hUo : IsOpen U := isOpen_iUnion fun _ => Metric.isOpen_ball
  have : T G S M α e b = Set.Icc M (M + α) ∩ U := by
    ext t
    constructor
    · intro ht
      obtain ⟨ε, hε, h⟩ := T_relopen G S hS M α hM e b t ht
      refine ⟨ht.1, mem_iUnion.2 ⟨⟨(t, ε), ht, hε, h⟩, Metric.mem_ball_self hε⟩⟩
    · rintro ⟨hI, hu⟩
      obtain ⟨⟨p, _, _, h⟩, hp⟩ := mem_iUnion.1 hu
      rw [Metric.mem_ball, Real.dist_eq] at hp
      exact h t hI hp
  rw [this]
  exact measurableSet_Icc.inter hUo.measurableSet


omit [Fintype E] in
lemma T_disj (G : MetricGraph V E) (S : ℝ → G.Point) (M α : ℝ) :
    Pairwise (Function.onFun Disjoint fun p : E × Bool => T G S M α p.1 p.2) := by
  rintro ⟨e, b⟩ ⟨e', b'⟩ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro t ⟨-, s, hs, hw⟩ ⟨-, s', hs', hw'⟩
  rw [hs] at hs'
  obtain ⟨rfl, h⟩ := inr_inj hs'
  apply hne
  have : b = b' := by
    rw [← h] at hw'
    cases b <;> cases b' <;> simp_all [win] <;> linarith
  rw [this]

lemma T_sum (G : MetricGraph V E) (S : ℝ → G.Point) (hS : G.IsPatrol S) (M α : ℝ)
    (hM : 0 ≤ M) :
    ∑ e, (volume (T G S M α e true) + volume (T G S M α e false)) ≤ ENNReal.ofReal α := by
  have h1 : ∑ e, (volume (T G S M α e true) + volume (T G S M α e false)) =
      volume (⋃ p : E × Bool, T G S M α p.1 p.2) := by
    rw [measure_iUnion (T_disj G S M α) (fun p => T_meas G S hS M α hM p.1 p.2), tsum_fintype,
      Fintype.sum_prod_type]
    simp [add_comm]
  rw [h1]
  calc _ ≤ volume (Set.Icc M (M + α)) := measure_mono (iUnion_subset fun p t ht => ht.1)
    _ = _ := by rw [Real.volume_Icc]; ring_nf

omit [Fintype E] in
lemma vol_image_le (G : MetricGraph V E) (S : ℝ → G.Point) (hS : G.IsPatrol S) (M α : ℝ)
    (hM : 0 ≤ M) (e : E) (b : Bool) :
    volume (off G S e '' T G S M α e b) ≤ volume (T G S M α e b) := by
  have := (T_lip G S hS M α hM e b).hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hausdorffMeasure_real] at this
  simpa using this

lemma lam_X_le (G : MetricGraph V E) (S : ℝ → G.Point) (hS : G.IsPatrol S) (M α : ℝ)
    (hM : 0 ≤ M) :
    G.lengthMeasure {x | ∃ t ∈ Set.Icc M (M + α), S t = x} ≤ ENNReal.ofReal α := by
  rw [lam_apply]
  refine le_trans (Finset.sum_le_sum fun e _ => ?_) (T_sum G S hS M α hM)
  calc _ ≤ volume (off G S e '' T G S M α e true ∪ off G S e '' T G S M α e false ∪
        {G.len e / 2}) := by
        apply measure_mono
        rintro x ⟨s, ⟨t, ht, hst⟩, rfl⟩
        have hs := s.2
        rcases lt_trichotomy (s:ℝ) (G.len e / 2) with h | h | h
        · exact Or.inl (Or.inl ⟨t, ⟨ht, s, hst, by simp [win, hs.1, h]⟩, off_eq G S e t s hst⟩)
        · exact Or.inr h
        · exact Or.inl (Or.inr ⟨t, ⟨ht, s, hst, by simp [win, hs.2, h]⟩, off_eq G S e t s hst⟩)
    _ ≤ volume (off G S e '' T G S M α e true) + volume (off G S e '' T G S M α e false) +
        volume ({G.len e / 2} : Set ℝ) := by
        refine (measure_union_le _ _).trans ?_
        gcongr
        exact measure_union_le _ _
    _ ≤ _ := by
        rw [Real.volume_singleton, add_zero]
        exact add_le_add (vol_image_le G S hS M α hM e true) (vol_image_le G S hS M α hM e false)

end L1Aux

theorem solution {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : MetricGraph V E) (hG : G.IsNetwork) (α : ℝ) (hα : 0 < α) :
    (∀ M : ℝ, 0 ≤ M → G.AttackGuarantee α (G.uniformAttack M) (α / G.totalLength)) ∧
      G.upperValue α ≤ α / G.totalLength := by
  obtain ⟨⟨e0⟩, -, -⟩ := hG
  have hμ : 0 < G.totalLength :=
    Finset.sum_pos (fun e _ => G.len_pos e) ⟨e0, Finset.mem_univ _⟩
  have hu := L1Aux.lam_univ G
  have hc0 : (G.lengthMeasure Set.univ)⁻¹ ≠ ⊤ := by
    rw [hu]; simpa using hμ
  have hA : ∀ M : ℝ, 0 ≤ M → G.AttackGuarantee α (G.uniformAttack M) (α / G.totalLength) := by
    intro M hM
    refine ⟨⟨?_⟩, ?_, ?_⟩
    · rw [MetricGraph.uniformAttack, ← Set.univ_prod_univ, Measure.prod_prod, Measure.smul_apply,
        Measure.dirac_apply_of_mem (Set.mem_univ M), mul_one, smul_eq_mul, hu]
      exact ENNReal.inv_mul_cancel (by simpa using hμ) ENNReal.ofReal_ne_top
    · have : {a : G.Point × ℝ | a.2 < 0} = Set.univ ×ˢ Set.Iio 0 := by ext a; simp
      rw [this, MetricGraph.uniformAttack, Measure.prod_prod,
        Measure.dirac_apply' _ measurableSet_Iio]
      simp [not_lt.mpr hM]
    · intro S hS
      set X := {x | ∃ t ∈ Set.Icc M (M + α), S t = x}
      have hsub : {a | G.Intercepts α S a} ⊆ X ×ˢ {M} ∪ Set.univ ×ˢ {M}ᶜ := by
        rintro ⟨x, τ⟩ ⟨t, ht, hx⟩
        by_cases hτ : τ = M
        · subst hτ; exact Or.inl ⟨⟨t, ht, hx⟩, rfl⟩
        · exact Or.inr ⟨trivial, hτ⟩
      have hle : G.uniformAttack M {a | G.Intercepts α S a} ≤
          (G.lengthMeasure Set.univ)⁻¹ * ENNReal.ofReal α := by
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
        rw [MetricGraph.uniformAttack, Measure.prod_prod, Measure.prod_prod,
          Measure.dirac_apply_of_mem (Set.mem_singleton M)]
        have : (Measure.dirac M) ({M}ᶜ : Set ℝ) = 0 := by
          rw [Measure.dirac_apply' _ (measurableSet_singleton M).compl]; simp
        rw [this, mul_zero, add_zero, mul_one, Measure.smul_apply, smul_eq_mul]
        exact mul_le_mul_right (L1Aux.lam_X_le G S hS M α hM) _
      refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hc0 ENNReal.ofReal_ne_top) hle).trans ?_
      rw [ENNReal.toReal_mul, hu, ENNReal.toReal_inv, ENNReal.toReal_ofReal hμ.le,
        ENNReal.toReal_ofReal hα.le]
      rw [div_eq_inv_mul]
  refine ⟨hA, ?_⟩
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨ν, hν⟩
    have hp : G.IsPatrol (fun _ => Sum.inl (G.src e0)) := fun t t' _ _ =>
      (L1Aux.dist_self_inl_le G _).trans (abs_nonneg _)
    exact ENNReal.toReal_nonneg.trans (hν.2.2 _ hp)
  · exact ⟨_, hA 0 le_rfl⟩
