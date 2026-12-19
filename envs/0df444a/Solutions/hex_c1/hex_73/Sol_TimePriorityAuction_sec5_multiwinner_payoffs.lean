-- Prove2me | solution 1 for TimePriorityAuction.sec5_multiwinner_payoffs
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:28:16.532892+00:00
-- url     : https://prove2.me/submissions/01ebf702-0c9b-44f4-b7bd-00cb7e87f045

import Mathlib


set_option autoImplicit false

open MeasureTheory ProbabilityTheory

open Set Filter Topology

open scoped ENNReal

private def tailSet (strict : Bool) (x : ℝ) := if strict then Ioi x else Ici x

private lemma tail (q : Bool) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    expMeasure r (tailSet q x) = ENNReal.ofReal (Real.exp (-(r * max x 0))) := by
  have := isProbabilityMeasure_expMeasure hr
  have hz : expMeasure r {x} = 0 :=
    withDensity_absolutelyContinuous volume (exponentialPDF r) (measure_singleton x)
  have e : expMeasure r (tailSet q x) = expMeasure r (Ioi x) := by
    cases q
    · exact (measure_congr (Ioi_ae_eq_Ici' hz)).symm
    · rfl
  rw [e, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  congr 1
  change (expMeasure r).real (Ioi x) = _
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
    ← cdf_eq_real, cdf_expMeasure_eq hr]
  split_ifs with h
  · rw [max_eq_left h]; ring
  · rw [max_eq_right (le_of_not_ge h)]; simp

private noncomputable def density {ι : Type*} [Fintype ι] (r d : ι → ℝ) (i : ι) (x : ℝ) : ℝ≥0∞ :=
  if 0 ≤ x then ENNReal.ofReal (r i * Real.exp (-(∑ j, r j * max (x+d j) 0))) else 0

set_option maxHeartbeats 900000 in
private lemma raceLaw {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hm : ∀ j, Measurable (X j))
    (hi : iIndepFun X P) {r : ι → ℝ} (hr : ∀ j, 0 < r j)
    (law : ∀ j, P.map (X j) = expMeasure (r j)) (i : ι) (q : ι → Bool)
    (d : ι → ℝ) (hd : d i = 0) :
    P {ω | ∀ j, j ≠ i → X j ω ∈ tailSet (q j) (X i ω + d j)} = ∫⁻ x, density r d i x := by
  let s := Finset.univ.erase i
  let Y := fun ω (j : s) => X j ω
  have hY : Measurable Y := measurable_pi_lambda _ (fun j => hm j)
  have hind : IndepFun (X i) Y P :=
    (hi.indepFun_finset {i} s (by simp [s]) hm).comp
      (measurable_pi_apply (⟨i,by simp⟩ : ({i} : Finset ι))) measurable_id
  let S := {p : ℝ × (s → ℝ) | ∀ j : s, p.2 j ∈ tailSet (q j) (p.1 + d j)}
  have hS : MeasurableSet S := by
    unfold S
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    unfold tailSet
    cases q j
    · exact measurableSet_le (measurable_fst.add_const _) ((measurable_pi_apply j).comp measurable_snd)
    · exact measurableSet_lt (measurable_fst.add_const _) ((measurable_pi_apply j).comp measurable_snd)
  have he : {ω | ∀ j, j ≠ i → X j ω ∈ tailSet (q j) (X i ω + d j)} =
      (fun ω => (X i ω, Y ω)) ⁻¹' S := by
    ext ω
    exact ⟨fun h j => h j (Finset.mem_erase.mp j.property).1,
      fun h j hj => h ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩⟩⟩
  rw [he, ← Measure.map_apply ((hm i).prodMk hY) hS,
    hind.map_prod_eq_prod_map_map (hm i).aemeasurable hY.aemeasurable, law, Measure.prod_apply hS]
  have pdf : expMeasure (r i) = volume.withDensity (exponentialPDF (r i)) := rfl
  rw [pdf, lintegral_withDensity_eq_lintegral_mul volume (f := exponentialPDF (r i))
    (measurable_exponentialPDFReal (r i)).ennreal_ofReal (measurable_measure_prodMk_left hS)]
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply]
  by_cases hx : 0 ≤ x
  · let A := fun j => tailSet (q j) (x + d j)
    have hA (j : ι) : MeasurableSet (A j) := by
      unfold A tailSet
      split
      · exact measurableSet_Ioi
      · exact measurableSet_Ici
    have ee : Y ⁻¹' (Prod.mk x ⁻¹' S) = ⋂ j ∈ s, X j ⁻¹' A j := by
      ext ω
      rw [mem_iInter₂]
      exact ⟨fun h j hj => h ⟨j,hj⟩,fun h j => h j j.property⟩
    rw [exponentialPDF_of_nonneg hx, Measure.map_apply hY (measurable_prodMk_left hS), ee,
      hi.meas_biInter (fun j _ => ⟨A j,hA j,rfl⟩)]
    have prob (j : ι) : P (X j ⁻¹' A j) = ENNReal.ofReal (Real.exp (-(r j * max (x+d j) 0))) := by
      rw [← Measure.map_apply (hm j) (hA j), law]
      exact tail (q j) (hr j) _
    simp_rw [prob]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => (Real.exp_pos _).le),
      ← Real.exp_sum, Finset.sum_neg_distrib, ← ENNReal.ofReal_mul (mul_nonneg (hr i).le
        (Real.exp_pos _).le), mul_assoc, ← Real.exp_add, ← neg_add, density, if_pos hx,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hd, add_zero, max_eq_left hx]
  · rw [exponentialPDF_of_neg (lt_of_not_ge hx), zero_mul, density, if_neg hx]

private lemma densityScale {ι : Type*} [Fintype ι] (r d : ι → ℝ) (i : ι) (hi : 0 < r i)
    {a b : ℝ} (ha : 0 < a) {x : ℝ}
    (e : 0 ≤ x → ∑ j, r j * max (x+d j) 0 = a*x + b) :
    density r d i x = ENNReal.ofReal (r i / a * Real.exp (-b)) * exponentialPDF a x := by
  unfold density
  split_ifs with h
  · rw [exponentialPDF_of_nonneg h, ← ENNReal.ofReal_mul (by positivity), e h,
      neg_add, Real.exp_add]
    congr 1
    field_simp
  · rw [exponentialPDF_of_neg (lt_of_not_ge h), mul_zero]

private lemma totalDensity {ι : Type*} [Fintype ι] (r d : ι → ℝ) (i : ι) (hi : 0 < r i)
    {a b : ℝ} (ha : 0 < a) (e : ∀ x : ℝ, 0 ≤ x → ∑ j, r j * max (x+d j) 0 = a*x + b) :
    (∫⁻ x, density r d i x).toReal = r i / a * Real.exp (-b) := by
  simp_rw [fun x => densityScale r d i hi ha (e x)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_exponentialPDF_eq_one ha, mul_one, ENNReal.toReal_ofReal (by positivity)]

private lemma boostedDensity {ι : Type*} [Fintype ι] (r d : ι → ℝ) (i : ι) (hi : 0 < r i)
    {a b T : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 ≤ T)
    (e : ∀ x : ℝ, 0 ≤ x → ∑ j, r j * max (x+d j) 0 = a*x + b * max (x-T) 0) :
    (∫⁻ x, density r d i x).toReal =
      r i / a * (1 - b / (a+b) * Real.exp (-(a*T))) := by
  have hab := add_pos ha hb
  have low : ∫⁻ x in Iic T, density r d i x =
      ENNReal.ofReal (r i / a) * ENNReal.ofReal (1 - Real.exp (-(a*T))) := by
    rw [setLIntegral_congr_fun measurableSet_Iic (g := fun x => ENNReal.ofReal (r i / a) *
      exponentialPDF a x) (by
        intro x hx
        have he := densityScale r d i hi ha (b := 0) (x := x) (fun h => by
          rw [e x h, max_eq_right (sub_nonpos.mpr hx), mul_zero])
        simpa using he)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_exponentialPDF_eq_antiDeriv ha, if_pos hT]
  have high : ∫⁻ x in Ioi T, density r d i x =
      ENNReal.ofReal (r i / (a+b) * Real.exp (-(-(b*T)))) *
        ENNReal.ofReal (Real.exp (-((a+b)*T))) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun x =>
      ENNReal.ofReal (r i / (a+b) * Real.exp (-(-(b*T)))) * exponentialPDF (a+b) x) (by
        intro x hx
        exact densityScale r d i hi hab (b := -(b*T)) (fun h => by
          rw [e x h, max_eq_left (sub_nonneg.mpr (mem_Ioi.mp hx).le)]; ring))]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← withDensity_apply _ measurableSet_Ioi]
    exact congrArg (_ * ·) (by simpa only [tailSet, if_true, max_eq_left hT] using! tail true hab T)
  rw [← lintegral_add_compl _ (measurableSet_Iic (a := T)), compl_Iic, low, high,
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le hT)))),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    mul_assoc (r i / (a+b)), ← Real.exp_add,
    show -(-(b*T)) + -((a+b)*T) = -(a*T) by ring]
  field_simp
  ring

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (nw nl : ℕ) (hnw : 1 ≤ nw) (hnl : 1 ≤ nl) (lam T : ℝ)
    (hlam : 0 < lam) (hT : 0 ≤ T) (k : Fin nw ⊕ Fin nl → ℝ) (hk : ∀ a, 0 < k a)
    (X : Fin nw ⊕ Fin nl → Ω → ℝ) (hXm : ∀ a, Measurable (X a)) (hind : iIndepFun X P)
    (hlaw : ∀ a, P.map (X a) = expMeasure (k a * lam)) :
    let eff : Fin nw ⊕ Fin nl → Ω → ℝ := fun a ω => Sum.elim (fun _ => X a ω - T) (fun _ => X a ω) a
    let Kw := ∑ i, k (Sum.inl i)
    let Kl := ∑ j, k (Sum.inr j)
    (∀ i : Fin nw, P.real {ω | ∀ a, a ≠ Sum.inl i → eff (Sum.inl i) ω ≤ eff a ω} =
        k (Sum.inl i) / Kw * (1 - Kl / (Kw + Kl) * Real.exp (-(lam * T * Kw)))) ∧
    (∀ j : Fin nl, P.real {ω | ∀ a, a ≠ Sum.inr j → eff (Sum.inr j) ω ≤ eff a ω} =
        k (Sum.inr j) / (Kw + Kl) * Real.exp (-(lam * T * Kw))) := by
  intro eff W L
  let r := fun a => k a * lam
  have hr : ∀ a, 0 < r a := fun a => mul_pos (hk a) hlam
  have hW : 0 < W := Finset.sum_pos (fun i _ => hk (.inl i))
    ⟨⟨0,hnw⟩, Finset.mem_univ _⟩
  have hL : 0 < L := Finset.sum_pos (fun j _ => hk (.inr j))
    ⟨⟨0,hnl⟩, Finset.mem_univ _⟩
  have hK := add_pos hW hL
  constructor
  · intro i
    let d : Fin nw ⊕ Fin nl → ℝ := Sum.elim (fun _ => 0) (fun _ => -T)
    have e : {ω | ∀ a, a ≠ Sum.inl i → eff (Sum.inl i) ω ≤ eff a ω} =
        {ω | ∀ a, a ≠ Sum.inl i → X a ω ∈ tailSet false (X (Sum.inl i) ω + d a)} := by
      ext ω
      simp [tailSet, Sum.forall, d, eff, sub_eq_add_neg]
    unfold Measure.real
    rw [e, raceLaw hXm hind hr hlaw (Sum.inl i) (fun _ => false) d rfl,
      boostedDensity r d _ (hr _) (mul_pos hW hlam) (mul_pos hL hlam) hT]
    · unfold r
      rw [← add_mul, show W * lam * T = lam * T * W by ring]
      field_simp
    · intro x hx
      rw [Fintype.sum_sum_type]
      simp [r, d, W, L, max_eq_left hx, sub_eq_add_neg, Finset.sum_mul]
  · intro j
    let d : Fin nw ⊕ Fin nl → ℝ := Sum.elim (fun _ => T) (fun _ => 0)
    have e : {ω | ∀ a, a ≠ Sum.inr j → eff (Sum.inr j) ω ≤ eff a ω} =
        {ω | ∀ a, a ≠ Sum.inr j → X a ω ∈ tailSet false (X (Sum.inr j) ω + d a)} := by
      ext ω
      simp [tailSet, Sum.forall, d, eff, le_sub_iff_add_le]
    unfold Measure.real
    rw [e, raceLaw hXm hind hr hlaw (Sum.inr j) (fun _ => false) d rfl,
      totalDensity r d _ (hr _) (mul_pos hK hlam) (b := lam*T*W)]
    · unfold r
      field_simp
    · intro x hx
      rw [Fintype.sum_sum_type]
      simp only [r, d, Sum.elim_inl, Sum.elim_inr, add_zero, max_eq_left hx,
        max_eq_left (add_nonneg hx hT), ← Finset.sum_mul]
      unfold L W
      ring
