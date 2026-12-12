-- Prove2me | solution 1 for ExPostPrivacy.stopped_mark_substitution
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:25:29.782243+00:00
-- url     : https://prove2.me/submissions/df55763c-4114-48e7-87e0-f0c8c78736a8

import Definitions.hex_34.hex_82.Def_ExPostPrivacy_Bridges
open MeasureTheory ProbabilityTheory Filter Topology ExPostPrivacy
open scoped ENNReal NNReal
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    {X : ℝ≥0 → Ω → Vec d} {τ : Ω → ℝ≥0}
omit [MeasurableSpace Ω] in
private theorem field_mono {s t : ℝ≥0} (h : s ≤ t) : bridgeField X s ≤ bridgeField X t := by
  let f := fun (x : Set.Iic t → Vec d) (u : Set.Iic s) => x ⟨u.val, u.property.trans h⟩
  let : MeasurableSpace Ω := bridgeField X t
  have hm : Measurable (fun w (u : Set.Iic t) => X u.val w) := Measurable.of_comap_le le_rfl
  exact ((show Measurable f by unfold f; fun_prop).comp hm).comap_le

private def app (n : ℕ) (t : ℝ≥0) : ℝ≥0 := (⌊(t:ℝ)*(n+1)⌋₊ : ℝ≥0) / (n+1)
private def state (X : ℝ≥0 → Ω → Vec d) (τ : Ω → ℝ≥0) (w : Ω) : ℝ≥0 × Vec d :=
  (τ w, fun i => liminf (fun n => X (app n (τ w)) w i) atTop)

private theorem app_le (n : ℕ) (t : ℝ≥0) : app n t ≤ t := by
  rw [← NNReal.coe_le_coe, app, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one,
    NNReal.coe_natCast, NNReal.coe_natCast, div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

private theorem app_lim (t : ℝ≥0) : Tendsto (fun n => app n t) atTop (𝓝 t) := by
  have hg : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  apply NNReal.tendsto_coe.mp
  simpa only [app, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one, NNReal.coe_natCast,
    Function.comp_def] using! (tendsto_nat_floor_mul_div_atTop t.property).comp hg

private theorem state_ae {μ : Measure Ω} (hc : ∀ᵐ w ∂μ, Continuous (fun t => X t w)) :
    state X τ =ᵐ[μ] (fun w => (τ w,X (τ w) w)) := by
  filter_upwards [hc] with w hw
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  exact ((((continuous_apply i).comp hw).tendsto _).comp (app_lim (τ w))).liminf_eq

private theorem state_meas {t : ℝ≥0} (hτ : Measurable τ) (h : ∀ w, τ w ≤ t)
    (hm : ∀ s ≤ t, Measurable (X s)) : Measurable (state X τ) := by
  have ha (n : ℕ) : Measurable (fun w => X (app n (τ w)) w) := by
    let f := fun p : ℕ × Ω => X (min ((p.1:ℝ≥0)/(n+1)) t) p.2
    have hf : Measurable f := measurable_from_prod_countable_right
      (fun j => hm _ (min_le_right ((j:ℝ≥0)/(n+1)) t))
    have hi : Measurable (fun w => ⌊(τ w:ℝ)*(n+1)⌋₊) := by apply Measurable.nat_floor; fun_prop
    have he : (fun w => X (app n (τ w)) w) = f ∘ (fun w => (⌊(τ w:ℝ)*(n+1)⌋₊,w)) := by
      funext w
      change X (app n (τ w)) w = X (min (app n (τ w)) t) w
      rw [min_eq_left ((app_le _ _).trans (h w))]
    rw [he]
    exact hf.comp (hi.prodMk measurable_id)
  exact hτ.prodMk (measurable_pi_lambda _ (fun i => Measurable.liminf
    (fun n => (measurable_pi_apply i).comp (ha n))))

private theorem state_local (ht : bridgeStop X τ) (t : ℝ≥0) (ht1 : t ≤ 1) :
    Measurable[bridgeField X t] (state X (fun w => min (τ w) t)) := by
  let : MeasurableSpace Ω := bridgeField X t
  have hm : Measurable (fun w (u : Set.Iic t) => X u.val w) := Measurable.of_comap_le le_rfl
  refine state_meas ?_ (fun _ => min_le_right _ _)
    (fun s hs => (measurable_pi_apply (⟨s,hs⟩ : Set.Iic t)).comp hm)
  apply measurable_of_Iic
  intro r
  by_cases hr : t ≤ r
  · have h : (fun w => min (τ w) t) ⁻¹' Set.Iic r = Set.univ :=
      Set.eq_univ_of_forall fun w => (min_le_right (τ w) t).trans hr
    rw [h]
    exact MeasurableSet.univ
  · have h : (fun w => min (τ w) t) ⁻¹' Set.Iic r = Set.univ ∩ {w | τ w ≤ r} := by
      ext w
      simp [hr]
    rw [h]
    exact field_mono (not_le.mp hr).le _ (ht.2.2.2 _ ((not_le.mp hr).le.trans ht1))

private theorem state_stop (ht : bridgeStop X τ)
    (hm : Measurable (Function.uncurry X)) {E : Set Ω} (he : stoppedEvent X τ E)
    {S : Set (ℝ≥0 × Vec d)} (hs : MeasurableSet S) :
    stoppedEvent X τ (E ∩ (state X τ ⁻¹' S)) := by
  have hX (s : ℝ≥0) : Measurable (X s) := hm.comp (measurable_const.prodMk measurable_id)
  refine ⟨he.1.inter (state_meas ht.1 ht.2.1 (fun s _ => hX s) hs), ?_⟩
  intro t ht1
  have hh : (E ∩ (state X τ ⁻¹' S)) ∩ {w | τ w ≤ t} =
      (E ∩ {w | τ w ≤ t}) ∩ (state X (fun w => min (τ w) t) ⁻¹' S) := by
    ext w
    by_cases h : τ w ≤ t <;> simp [state,h]
  rw [hh]
  exact (he.2 t ht1).inter (state_local ht t ht1 hs)

variable {U : Type} [MeasurableSpace U] {μ : Measure Ω} {R Z : Ω → U}

private theorem before_one
    (hi : ∀ t : ℝ≥0, t < 1 → ∀ E : Set Ω, stoppedEvent X τ E → ∀ S : Set U, MeasurableSet S →
      μ ((E ∩ {w | τ w ≤ t}) ∩ (R ⁻¹' S)) = μ (E ∩ {w | τ w ≤ t}) * μ.map Z S)
    {E : Set Ω} (he : stoppedEvent X τ E) {S : Set U} (hs : MeasurableSet S) :
    μ ((E ∩ {w | τ w < 1}) ∩ (R ⁻¹' S)) = μ (E ∩ {w | τ w < 1}) * μ.map Z S := by
  obtain ⟨u,hu,hu',hul⟩ := exists_seq_strictMono_tendsto' (zero_lt_one : (0 : ℝ≥0) < 1)
  let D := fun m => E ∩ {w | τ w ≤ u m}
  have hd : Monotone D := fun i j hij _ h => ⟨h.1, h.2.trans (hu.monotone hij)⟩
  have ha : Monotone (fun m => D m ∩ (R ⁻¹' S)) :=
    fun _ _ hij => Set.inter_subset_inter_left _ (hd hij)
  have hD : E ∩ {w | τ w < 1} = ⋃ m, D m := by
    ext w
    constructor
    · intro h
      obtain ⟨m,hm⟩ := (hul.eventually (lt_mem_nhds h.2)).exists
      exact Set.mem_iUnion.mpr ⟨m,h.1,hm.le⟩
    · intro h
      obtain ⟨m,hm⟩ := Set.mem_iUnion.mp h
      exact ⟨hm.1,lt_of_le_of_lt hm.2 (hu' m).2⟩
  rw [hD, Set.iUnion_inter, ha.measure_iUnion, hd.measure_iUnion, ENNReal.iSup_mul]
  exact iSup_congr fun m => hi _ (hu' m).2 _ he _ hs

private theorem before_law [IsProbabilityMeasure μ] (ht : bridgeStop X τ)
    (hm : Measurable (Function.uncurry X)) (hr : Measurable R)
    (hi : ∀ t : ℝ≥0, t < 1 → ∀ E : Set Ω, stoppedEvent X τ E → ∀ S : Set U, MeasurableSet S →
      μ ((E ∩ {w | τ w ≤ t}) ∩ (R ⁻¹' S)) = μ (E ∩ {w | τ w ≤ t}) * μ.map Z S)
    {E : Set Ω} (he : stoppedEvent X τ E) :
    let P := μ.restrict (E ∩ {w | τ w < 1})
    P.map (fun w => (state X τ w,R w)) = (P.map (state X τ)).prod (μ.map Z) := by
  have hx : Measurable (state X τ) := state_meas ht.1 ht.2.1
    (fun s _ => hm.comp (measurable_const.prodMk measurable_id))
  apply Measure.ext_prod
  intro A S ha hs
  rw [Measure.map_apply (hx.prodMk hr) (ha.prod hs), Measure.prod_prod, Measure.map_apply hx ha,
    Measure.restrict_apply ((hx.prodMk hr) (ha.prod hs)), Measure.restrict_apply (hx ha)]
  have eq1 : ((fun w => (state X τ w,R w)) ⁻¹' (A ×ˢ S)) ∩ (E ∩ {w | τ w < 1}) =
      ((E ∩ (state X τ ⁻¹' A)) ∩ {w | τ w < 1}) ∩ (R ⁻¹' S) := by
    ext
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
    tauto
  have eq2 : (state X τ ⁻¹' A) ∩ (E ∩ {w | τ w < 1}) =
      (E ∩ (state X τ ⁻¹' A)) ∩ {w | τ w < 1} := by ext; simp only [Set.mem_inter_iff]; tauto
  rw [eq1, eq2, before_one hi (state_stop ht hm he ha) hs]
theorem solution {d : ℕ} {Ω U V : Type}
    [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure Ω) (hp : IsProbabilityMeasure μ)
    (X : ℝ≥0 → Ω → Vec d) (hm : Measurable (Function.uncurry X))
    (hc : ∀ᵐ w ∂μ, Continuous (fun t => X t w)) (τ : Ω → ℝ≥0) (ht : bridgeStop X τ)
    (R Z : Ω → U) (hr : Measurable R) (hz : Measurable Z)
    (hi : ∀ t : ℝ≥0, t < 1 → ∀ E : Set Ω, stoppedEvent X τ E → ∀ S : Set U, MeasurableSet S →
      μ ((E ∩ {w | τ w ≤ t}) ∩ (R ⁻¹' S)) = μ (E ∩ {w | τ w ≤ t}) * μ.map Z S)
    (F : ℝ≥0 × Vec d × U → V) (hf : Measurable F)
    (h1 : ∀ x z z', F (1,x,z) = F (1,x,z')) :
    ∀ E : Set Ω, stoppedEvent X τ E → ∀ S : Set V, MeasurableSet S →
      μ (E ∩ ((fun w => F (τ w,X (τ w) w,R w)) ⁻¹' S)) =
        ∫⁻ w in E, μ ((fun v => F (τ w,X (τ w) w,Z v)) ⁻¹' S) ∂μ := by
  intro E he S hs
  let Y := fun w => (τ w,X (τ w) w)
  let D := {w | τ w < 1}
  let P := μ.restrict (E ∩ D)
  let Q := μ.restrict (E \ D)
  let H := fun p : (ℝ≥0 × Vec d) × U => F (p.1.1,p.1.2,p.2)
  let f := fun w => F (τ w,X (τ w) w,R w)
  let g := fun p : Ω × Ω => F (τ p.1,X (τ p.1) p.1,Z p.2)
  have hd : MeasurableSet D := ht.1 measurableSet_Iio
  have hY : Measurable Y := ht.1.prodMk (hm.comp (ht.1.prodMk measurable_id))
  have hH : Measurable H := hf.comp (by fun_prop)
  have hF : Measurable f := hH.comp (hY.prodMk hr)
  have hG : Measurable g := hH.comp (hY.prodMap hz)
  have hL : P.map f = (P.prod μ).map g := by
    have hy : state X τ =ᵐ[P] Y := ae_restrict_of_ae (state_ae (τ := τ) hc)
    have heq : P.map (fun w => (Y w,R w)) = (P.map Y).prod (μ.map Z) := by
      rw [← Measure.map_congr hy, ← before_law ht hm hr hi he]
      exact Measure.map_congr (hy.symm.prodMk (EventuallyEq.rfl))
    rw [Measure.map_prod_map _ _ hY hz] at heq
    have h := congrArg (fun ν => ν.map H) heq
    rw [Measure.map_map hH (hY.prodMk hr), Measure.map_map hH (hY.prodMap hz)] at h
    exact h
  have hQ : Q.map f = (Q.prod μ).map g := by
    have h0 : (Q.prod μ).map Prod.fst = Q := by simp
    have heq : (f ∘ Prod.fst) =ᵐ[Q.prod μ] g := by
      have hmem : ∀ᵐ p ∂Q.prod μ, p.1 ∈ E \ D :=
        (ae_map_iff measurable_fst.aemeasurable (he.1.diff hd)).mp
          (by rw [h0]; exact ae_restrict_mem (he.1.diff hd))
      filter_upwards [hmem] with p hp
      have ht1 : τ p.1 = 1 := le_antisymm (ht.2.1 _) (not_lt.mp hp.2)
      simp only [Function.comp_apply, f, g, ht1]
      exact h1 _ _ _
    rw [← Measure.map_congr heq, ← Measure.map_map hF measurable_fst, h0]
  have heq : (μ.restrict E).map f = ((μ.restrict E).prod μ).map g := by
    have hsum : P + Q = μ.restrict E := Measure.restrict_inter_add_sdiff E hd
    rw [← hsum, Measure.map_add _ _ hF, Measure.add_prod, Measure.map_add _ _ hG, hL, hQ]
  rw [Set.inter_comm, ← Measure.restrict_apply (hF hs), ← Measure.map_apply hF hs, heq,
    Measure.map_apply hG hs, Measure.prod_apply (hG hs)]
  rfl
