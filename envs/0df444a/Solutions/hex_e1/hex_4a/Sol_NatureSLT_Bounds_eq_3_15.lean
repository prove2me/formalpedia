-- Prove2me | solution 1 for NatureSLT.Bounds.eq_3_15
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:29:44.600948+00:00
-- url     : https://prove2.me/submissions/382eb2e5-c7db-44c6-8b72-1015dc473540

import Mathlib
import Definitions.hex_e9.hex_8e.Def_NatureSLT_Bounds_annealedEntropy
import Definitions.hex_19.hex_6b.Def_NatureSLT_Bounds_growthFunction
import Definitions.hex_ab.hex_7b.Def_NatureSLT_Bounds_levelIndicators

open MeasureTheory

set_option autoImplicit false

namespace NSLTCex

open Cardinal Set

/-- A subset of `[0,1]` of positive outer measure whose every subset of smaller cardinality is
Lebesgue-null (take one of least cardinality). -/
theorem exists_minA : ∃ A : Set ℝ, A ⊆ Icc 0 1 ∧ volume A ≠ 0 ∧
    ∀ B ⊆ A, #B < #A → volume B = 0 := by
  let Q : Set Cardinal.{0} := {κ | ∃ A : Set ℝ, A ⊆ Icc 0 1 ∧ volume A ≠ 0 ∧ #A = κ}
  have hQ : Q.Nonempty := ⟨_, Icc 0 1, subset_rfl, by simp, rfl⟩
  obtain ⟨κ, ⟨A, hA1, hA2, rfl⟩, hmin⟩ := wellFounded_lt.has_min Q hQ
  refine ⟨A, hA1, hA2, fun B hB hlt => ?_⟩
  by_contra h
  exact hmin _ ⟨B, hB.trans hA1, h, rfl⟩ hlt

noncomputable def A : Set ℝ := Classical.choose exists_minA

theorem A_sub : A ⊆ Icc 0 1 := (Classical.choose_spec exists_minA).1
theorem A_pos : volume A ≠ 0 := (Classical.choose_spec exists_minA).2.1
theorem A_min : ∀ B ⊆ A, #B < #A → volume B = 0 := (Classical.choose_spec exists_minA).2.2

theorem A_fin : volume A ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (measure_mono A_sub)

theorem A_inf : ℵ₀ ≤ #A := by
  rw [Cardinal.aleph0_le_mk_iff, Set.infinite_coe_iff]
  intro hfin
  exact A_pos (hfin.measure_zero volume)

/-- The sample space: the initial well-order of cardinality `#A`. -/
abbrev X : Type := (#A).ord.ToType

theorem mk_X : #X = #A := Cardinal.mk_ord_toType _

noncomputable def e0 : X ≃ A := Classical.choice (Cardinal.eq.1 mk_X)

noncomputable def e (x : X) : ℝ := (e0 x : ℝ)

theorem e_range : range e = A := by
  ext r
  constructor
  · rintro ⟨x, rfl⟩
    exact (e0 x).2
  · intro hr
    exact ⟨e0.symm ⟨r, hr⟩, by simp [e]⟩

theorem mk_Iio_lt' (z : X) : #(Iio z) < #A := by
  simpa using Cardinal.mk_Iio_lt (α := (#A).ord.ToType) z (by simp)

/-- The outer measure pulled back from Lebesgue outer measure along `e`. -/
noncomputable def ν : OuterMeasure X := OuterMeasure.comap e (volume : Measure ℝ).toOuterMeasure

theorem ν_apply (s : Set X) : ν s = volume (e '' s) := by
  simp [ν, OuterMeasure.comap_apply]

noncomputable instance instMS : MeasurableSpace X := ν.caratheodory

theorem meas_of_null {s : Set X} (hs : ν s = 0) : MeasurableSet s := by
  rw [OuterMeasure.isCaratheodory_iff_le]
  intro t
  have h1 : ν (t ∩ s) = 0 := le_antisymm (hs ▸ measure_mono inter_subset_right) bot_le
  rw [h1, zero_add]
  exact measure_mono diff_subset

theorem ν_Iio (z : X) : ν (Iio z) = 0 := by
  rw [ν_apply]
  apply A_min
  · rintro r ⟨x, _, rfl⟩; exact (e0 x).2
  · exact (Cardinal.mk_image_le).trans_lt (mk_Iio_lt' z)

theorem meas_Iio (z : X) : MeasurableSet (Iio z) := meas_of_null (ν_Iio z)

theorem exists_gt (z : X) : ∃ a : X, z < a := by
  by_contra h
  push_neg at h
  have hsub : (univ : Set X) ⊆ insert z (Iio z) := by
    intro x _
    rcases (h x).lt_or_eq with hx | hx
    · exact Or.inr hx
    · exact Or.inl hx
  have h1 : #(univ : Set X) ≤ #(Iio z) + 1 :=
    (Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_insert_le)
  have h2 : #(Iio z) + 1 < #A :=
    Cardinal.add_lt_of_lt A_inf (mk_Iio_lt' z) (Cardinal.one_lt_aleph0.trans_le A_inf)
  rw [Cardinal.mk_univ, mk_X] at h1
  exact lt_irrefl _ (h1.trans_lt h2)

noncomputable instance : Nonempty X := by
  have hne : A.Nonempty := nonempty_of_measure_ne_zero A_pos
  exact ⟨e0.symm ⟨hne.some, hne.some_mem⟩⟩

noncomputable def P0 : Measure X := ν.toMeasure le_rfl

theorem P0_univ : P0 univ = volume A := by
  rw [P0, toMeasure_apply _ _ MeasurableSet.univ, ν_apply, image_univ, e_range]

theorem P0_Iio (z : X) : P0 (Iio z) = 0 := by
  rw [P0, toMeasure_apply _ _ (meas_Iio z), ν_Iio]

noncomputable def P : Measure X := (volume A)⁻¹ • P0

instance P_prob : IsProbabilityMeasure P := by
  constructor
  rw [P, Measure.smul_apply, P0_univ, smul_eq_mul, ENNReal.inv_mul_cancel A_pos A_fin]

theorem P_Iio (z : X) : P (Iio z) = 0 := by
  rw [P, Measure.smul_apply, P0_Iio, smul_zero]


/-! ## Measurability of the embedding `e` -/

theorem e_injective : Function.Injective e := by
  intro x y h
  exact e0.injective (Subtype.ext h)

theorem e_meas : Measurable e := by
  intro B hB
  show MeasurableSet[ν.caratheodory] (e ⁻¹' B)
  rw [OuterMeasure.isCaratheodory_iff_le]
  intro t
  rw [ν_apply, ν_apply, ν_apply, Set.image_inter_preimage, Set.image_diff_preimage,
    measure_inter_add_diff _ hB]

/-! ## The threshold class -/

noncomputable def Q (a : X) (z : X) : ℝ := if z < a then 1 else 0

theorem Q01 (a z : X) : Q a z = 0 ∨ Q a z = 1 := by
  unfold Q; split_ifs <;> simp

theorem Q_meas (a : X) : Measurable (Q a) :=
  Measurable.ite (meas_Iio a) measurable_const measurable_const

theorem Q_int (a : X) : ∫ x, Q a x ∂P = 0 := by
  apply integral_eq_zero_of_ae
  rw [Filter.EventuallyEq, ae_iff]
  apply measure_mono_null _ (P_Iio a)
  intro x hx
  simp only [Set.mem_setOf_eq, Pi.zero_apply] at hx
  by_contra h
  exact hx (by unfold Q; rw [if_neg (by simpa using h)])

theorem Q_le_one (a z : X) : Q a z ≤ 1 := by unfold Q; split_ifs <;> norm_num
theorem Q_nonneg (a z : X) : 0 ≤ Q a z := by unfold Q; split_ifs <;> norm_num

/-- For every finite sample there is a threshold above all its points. -/
theorem exists_above {n : ℕ} (hn : 0 < n) (z : Fin n → X) : ∃ a : X, ∀ i, z i < a := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨a, ha⟩ := exists_gt (Finset.univ.sup' Finset.univ_nonempty z)
  exact ⟨a, fun i => (Finset.le_sup' z (Finset.mem_univ i)).trans_lt ha⟩

theorem dev_eq_one {n : ℕ} (hn : 0 < n) (z : Fin n → X) :
    ∃ a : X, |∫ x, Q a x ∂P - (1 / (n : ℝ)) * ∑ i, Q a (z i)| = 1 := by
  obtain ⟨a, ha⟩ := exists_above hn z
  refine ⟨a, ?_⟩
  have : ∀ i, Q a (z i) = 1 := fun i => by simp [Q, ha i]
  simp only [Q_int, this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [one_div, inv_mul_cancel₀ hn']
  norm_num

theorem dev_le_one {n : ℕ} (hn : 0 < n) (z : Fin n → X) (a : X) :
    |∫ x, Q a x ∂P - (1 / (n : ℝ)) * ∑ i, Q a (z i)| ≤ 1 := by
  rw [Q_int, zero_sub, abs_neg]
  have h0 : 0 ≤ ∑ i, Q a (z i) := Finset.sum_nonneg (fun i _ => Q_nonneg a (z i))
  have h1 : ∑ i, Q a (z i) ≤ n := by
    calc ∑ i, Q a (z i) ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => Q_le_one a (z i))
      _ = n := by simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [abs_of_nonneg (by positivity)]
  rw [one_div, inv_mul_le_iff₀ hn']
  linarith

theorem dev_meas {n : ℕ} (hn : 0 < n) (t : ℝ) :
    MeasurableSet {z : Fin n → X | ∃ a, t < |∫ x, Q a x ∂P - (1 / (n : ℝ)) * ∑ i, Q a (z i)|} := by
  by_cases ht : t < 1
  · convert MeasurableSet.univ
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    obtain ⟨a, ha⟩ := dev_eq_one hn z
    exact ⟨a, by rw [ha]; exact ht⟩
  · convert MeasurableSet.empty
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_lt]
    intro a
    exact (dev_le_one hn z a).trans (le_of_not_gt ht)

/-! ## Counting separations: `N(w) = #distinct values + 1` -/

noncomputable def pat {n : ℕ} (w : Fin n → X) : Option X → (Fin n → ℝ)
  | none => fun _ => 1
  | some y => fun i => Q y (w i)

theorem range_eq {n : ℕ} (w : Fin n → X) :
    Set.range (fun a : X => fun i : Fin n => Q a (w i)) =
      pat w '' {o | ∀ y, o = some y → y ∈ Finset.univ.image w} := by
  classical
  ext v
  constructor
  · rintro ⟨a, rfl⟩
    by_cases hall : ∀ i, w i < a
    · refine ⟨none, by simp, ?_⟩
      funext i; simp [pat, Q, hall i]
    · push_neg at hall
      let S := (Finset.univ.filter (fun i => a ≤ w i)).image w
      have hS : S.Nonempty := by
        obtain ⟨i, hi⟩ := hall
        exact ⟨w i, Finset.mem_image.2 ⟨i, by simp [hi], rfl⟩⟩
      let y := S.min' hS
      have hyS : y ∈ S := S.min'_mem hS
      obtain ⟨j, hj, hjy⟩ := Finset.mem_image.1 hyS
      have hay : a ≤ y := by
        rw [← hjy]; exact (Finset.mem_filter.1 hj).2
      refine ⟨some y, ?_, ?_⟩
      · intro y' hy'
        cases hy'
        exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hjy⟩
      · funext i
        simp only [pat, Q]
        by_cases h1 : w i < a
        · simp [h1, lt_of_lt_of_le h1 hay]
        · have hwS : w i ∈ S := Finset.mem_image.2 ⟨i, by simp [le_of_not_gt h1], rfl⟩
          have : y ≤ w i := S.min'_le _ hwS
          simp [h1, not_lt.2 this]
  · rintro ⟨o, ho, rfl⟩
    cases o with
    | none =>
      by_cases hn : n = 0
      · subst hn
        obtain ⟨a⟩ := (inferInstance : Nonempty X)
        exact ⟨a, funext fun i => i.elim0⟩
      · obtain ⟨a, ha⟩ := exists_above (Nat.pos_of_ne_zero hn) w
        exact ⟨a, funext fun i => by simp [pat, Q, ha i]⟩
    | some y => exact ⟨y, rfl⟩

theorem pat_injOn {n : ℕ} (w : Fin n → X) :
    Set.InjOn (pat w) {o | ∀ y, o = some y → y ∈ Finset.univ.image w} := by
  classical
  have key : ∀ y y' : X, y ∈ Finset.univ.image w → y < y' → pat w (some y) ≠ pat w (some y') := by
    intro y y' hy hlt heq
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    have := congrFun heq i
    simp [pat, Q, hlt] at this
  have key2 : ∀ y : X, y ∈ Finset.univ.image w → pat w (some y) ≠ pat w none := by
    intro y hy heq
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    have := congrFun heq i
    simp [pat, Q] at this
  intro o ho o' ho' heq
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some y' => exact absurd heq.symm (key2 y' (ho' y' rfl))
  | some y =>
    cases o' with
    | none => exact absurd heq (key2 y (ho y rfl))
    | some y' =>
      rcases lt_trichotomy y y' with h | h | h
      · exact absurd heq (key y y' (ho y rfl) h)
      · rw [h]
      · exact absurd heq.symm (key y' y (ho' y' rfl) h)

theorem numSep_eq {n : ℕ} (w : Fin n → X) :
    NatureSLT.Bounds.numSeparations Q w = (Finset.univ.image w).card + 1 := by
  classical
  unfold NatureSLT.Bounds.numSeparations
  rw [range_eq, Set.ncard_image_of_injOn (pat_injOn w)]
  have : {o : Option X | ∀ y, o = some y → y ∈ Finset.univ.image w} =
      ↑(insert none ((Finset.univ.image w).image some)) := by
    ext o
    cases o <;> simp
  rw [this, Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Option.some_injective X)]

theorem card_image_eq_cls {n : ℕ} (w : Fin n → X) :
    (Finset.univ.image w).card =
      (Finset.univ.image (fun i => Finset.univ.filter (fun j => w j = w i))).card := by
  classical
  let g : X → Finset (Fin n) := fun y => Finset.univ.filter (fun j => w j = y)
  have h1 : Finset.univ.image (fun i => Finset.univ.filter (fun j => w j = w i)) =
      (Finset.univ.image w).image g := by
    rw [Finset.image_image]; rfl
  rw [h1]; symm; apply Finset.card_image_of_injOn
  intro y hy y' _ hgy
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
  have : i ∈ g (w i) := by simp [g]
  rw [hgy] at this
  simpa [g] using this

theorem numSep_meas {n : ℕ} :
    Measurable fun w : Fin n → X => (NatureSLT.Bounds.numSeparations Q w : ℝ) := by
  classical
  let Φ : (Fin n → X) → (Fin n → Fin n → Bool) := fun w i j => decide (w j = w i)
  let Ψ : (Fin n → Fin n → Bool) → ℝ := fun R =>
    ((Finset.univ.image (fun i => Finset.univ.filter (fun j => R i j = true))).card + 1 : ℕ)
  have hΦ : Measurable Φ := by
    refine measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j => ?_))
    have hs : MeasurableSet {w : Fin n → X | w j = w i} := by
      have : {w : Fin n → X | w j = w i} = {w | e (w j) = e (w i)} := by
        ext w; simp [e_injective.eq_iff]
      rw [this]
      exact measurableSet_eq_fun (e_meas.comp (measurable_pi_apply j))
        (e_meas.comp (measurable_pi_apply i))
    have : (fun w : Fin n → X => Φ w i j) = fun w => if w j = w i then true else false := by
      funext w; simp [Φ]
    rw [this]
    exact Measurable.ite hs measurable_const measurable_const
  have hΨ : Measurable Ψ := measurable_of_countable Ψ
  have : (fun w : Fin n → X => (NatureSLT.Bounds.numSeparations Q w : ℝ)) = Ψ ∘ Φ := by
    funext w
    simp only [Function.comp, Ψ, Φ, numSep_eq, card_image_eq_cls, decide_eq_true_eq]
  rw [this]
  exact hΨ.comp hΦ

theorem numSep_le {n : ℕ} (w : Fin n → X) : (NatureSLT.Bounds.numSeparations Q w : ℝ) ≤ n + 1 := by
  classical
  rw [numSep_eq]
  have : (Finset.univ.image w).card ≤ n := (Finset.card_image_le).trans (by simp)
  exact_mod_cast Nat.add_le_add_right this 1

theorem annealed_le (n : ℕ) : NatureSLT.Bounds.annealedEntropy P Q n ≤ Real.log (n + 1) := by
  unfold NatureSLT.Bounds.annealedEntropy
  set I := ∫ z, (NatureSLT.Bounds.numSeparations Q z : ℝ) ∂(Measure.pi fun _ : Fin n => P)
  have hI0 : 0 ≤ I := integral_nonneg (fun z => by positivity)
  have hI1 : I ≤ n + 1 := by
    have := integral_mono_of_nonneg (μ := Measure.pi fun _ : Fin n => P)
      (f := fun z => (NatureSLT.Bounds.numSeparations Q z : ℝ)) (g := fun _ => (n : ℝ) + 1)
      (Filter.Eventually.of_forall (fun z => by positivity)) (integrable_const _)
      (Filter.Eventually.of_forall numSep_le)
    simpa using this
  rcases hI0.lt_or_eq with h | h
  · exact Real.log_le_log h hI1
  · rw [← h, Real.log_zero]; exact Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])


/-! ## Growth function bound -/

theorem growth_le (n : ℕ) : NatureSLT.Bounds.growthFunction Q n ≤ Real.log (n + 1) := by
  unfold NatureSLT.Bounds.growthFunction
  have hS0 : 0 ≤ ⨆ z : Fin n → X, (NatureSLT.Bounds.numSeparations Q z : ℝ) :=
    Real.iSup_nonneg (fun z => by positivity)
  have hS1 : (⨆ z : Fin n → X, (NatureSLT.Bounds.numSeparations Q z : ℝ)) ≤ n + 1 :=
    ciSup_le numSep_le
  rcases hS0.lt_or_eq with h | h
  · exact Real.log_le_log h hS1
  · rw [← h, Real.log_zero]; exact Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])

/-! ## Complementary thresholds (risk one) for the relative deviation -/

noncomputable def Qc (a : X) (z : X) : ℝ := 1 - Q a z

theorem Qc01 (a z : X) : Qc a z = 0 ∨ Qc a z = 1 := by
  unfold Qc; rcases Q01 a z with h | h <;> simp [h]

theorem Qc_meas (a : X) : Measurable (Qc a) := measurable_const.sub (Q_meas a)

theorem Qc_int (a : X) : ∫ x, Qc a x ∂P = 1 := by
  have : (fun x => Qc a x) =ᵐ[P] fun _ => (1 : ℝ) := by
    rw [Filter.EventuallyEq, ae_iff]
    apply measure_mono_null _ (P_Iio a)
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    by_contra h
    exact hx (by unfold Qc Q; rw [if_neg (by simpa using h)]; norm_num)
  rw [integral_congr_ae this]
  simp

theorem rel_eq {n : ℕ} (z : Fin n → X) (a : X) :
    (∫ x, Qc a x ∂P - (1 / (n : ℝ)) * ∑ i, Qc a (z i)) / Real.sqrt (∫ x, Qc a x ∂P) =
      1 - (1 / (n : ℝ)) * ∑ i, Qc a (z i) := by
  rw [Qc_int, Real.sqrt_one, div_one]

theorem rel_eq_one {n : ℕ} (hn : 0 < n) (z : Fin n → X) :
    ∃ a : X, 1 - (1 / (n : ℝ)) * ∑ i, Qc a (z i) = 1 := by
  obtain ⟨a, ha⟩ := exists_above hn z
  refine ⟨a, ?_⟩
  have : ∀ i, Qc a (z i) = 0 := fun i => by simp [Qc, Q, ha i]
  simp [this]

theorem rel_le_one {n : ℕ} (z : Fin n → X) (a : X) :
    1 - (1 / (n : ℝ)) * ∑ i, Qc a (z i) ≤ 1 := by
  have h0 : 0 ≤ ∑ i, Qc a (z i) :=
    Finset.sum_nonneg (fun i _ => by rcases Qc01 a (z i) with h | h <;> rw [h] <;> norm_num)
  have : 0 ≤ (1 / (n : ℝ)) * ∑ i, Qc a (z i) := mul_nonneg (by positivity) h0
  linarith

theorem rel_meas {n : ℕ} (hn : 0 < n) (t : ℝ) :
    MeasurableSet {z : Fin n → X | ∃ a, 0 < ∫ x, Qc a x ∂P ∧
      t < (∫ x, Qc a x ∂P - (1 / (n : ℝ)) * ∑ i, Qc a (z i)) / Real.sqrt (∫ x, Qc a x ∂P)} := by
  simp only [Qc_int, Real.sqrt_one, div_one, zero_lt_one, true_and]
  by_cases ht : t < 1
  · convert MeasurableSet.univ
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    obtain ⟨a, ha⟩ := rel_eq_one hn z
    exact ⟨a, by rw [ha]; exact ht⟩
  · convert MeasurableSet.empty
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_lt]
    intro a
    exact (rel_le_one z a).trans (le_of_not_gt ht)

theorem numSep_c {n : ℕ} (w : Fin n → X) :
    NatureSLT.Bounds.numSeparations Qc w = NatureSLT.Bounds.numSeparations Q w := by
  unfold NatureSLT.Bounds.numSeparations
  have : Set.range (fun a : X => fun i : Fin n => Qc a (w i)) =
      (fun v : Fin n → ℝ => fun i => 1 - v i) '' Set.range (fun a : X => fun i : Fin n => Q a (w i)) := by
    rw [← Set.range_comp]; rfl
  rw [this, Set.ncard_image_of_injective]
  intro v v' h
  funext i
  have := congrFun h i
  simp only at this
  linarith

theorem numSepc_meas {n : ℕ} :
    Measurable fun w : Fin n → X => (NatureSLT.Bounds.numSeparations Qc w : ℝ) := by
  simp only [numSep_c]; exact numSep_meas

theorem annealedc_le (n : ℕ) : NatureSLT.Bounds.annealedEntropy P Qc n ≤ Real.log (n + 1) := by
  unfold NatureSLT.Bounds.annealedEntropy
  simp only [numSep_c]
  exact annealed_le n

theorem growthc_le (n : ℕ) : NatureSLT.Bounds.growthFunction Qc n ≤ Real.log (n + 1) := by
  unfold NatureSLT.Bounds.growthFunction
  simp only [numSep_c]
  exact growth_le n

/-- Numerics: `4 exp((H/60 - (9/10)²/4)·60) < 1` whenever `H ≤ log 121`. -/
theorem num_rel (H : ℝ) (hH : H ≤ Real.log ((2 * 60 : ℕ) + 1)) :
    4 * Real.exp ((H / ((60 : ℕ) : ℝ) - (9 / 10 : ℝ) ^ 2 / 4) * ((60 : ℕ) : ℝ)) < 1 := by
  have h1 : (H / ((60 : ℕ) : ℝ) - (9 / 10 : ℝ) ^ 2 / 4) * ((60 : ℕ) : ℝ) ≤ Real.log 121 - 12 := by
    push_cast at hH ⊢
    have : (H / 60 - (9 / 10) ^ 2 / 4) * 60 = H - 243 / 20 := by ring
    rw [this]; norm_num at hH ⊢; linarith
  have h2 : Real.exp (Real.log 121 - 12) = 121 / Real.exp 12 := by
    rw [Real.exp_sub, Real.exp_log (by norm_num)]
  have h3 : (4096 : ℝ) ≤ Real.exp 12 := by
    have h2' : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc (4096 : ℝ) = 2 ^ 12 := by norm_num
      _ ≤ Real.exp 1 ^ 12 := by gcongr
  have h4 := h2 ▸ Real.exp_le_exp.2 h1
  have h5 : 121 / Real.exp 12 ≤ 121 / 4096 := by gcongr
  linarith

/-- Numerics: `4 exp((G/40 - (1/2)²)·40) < 1` whenever `G ≤ log 81`. -/
theorem num_abs (H : ℝ) (hH : H ≤ Real.log ((2 * 40 : ℕ) + 1)) :
    4 * Real.exp ((H / ((40 : ℕ) : ℝ) - (1 / 2 : ℝ) ^ 2) * ((40 : ℕ) : ℝ)) < 1 := by
  have h1 : (H / ((40 : ℕ) : ℝ) - (1 / 2 : ℝ) ^ 2) * ((40 : ℕ) : ℝ) ≤ Real.log 81 - 10 := by
    push_cast at hH ⊢
    have : (H / 40 - (1 / 2) ^ 2) * 40 = H - 10 := by ring
    rw [this]; norm_num at hH ⊢; linarith
  have h2 : Real.exp (Real.log 81 - 10) = 81 / Real.exp 10 := by
    rw [Real.exp_sub, Real.exp_log (by norm_num)]
  have h3 : (1024 : ℝ) ≤ Real.exp 10 := by
    have h2' : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc (1024 : ℝ) = 2 ^ 10 := by norm_num
      _ ≤ Real.exp 1 ^ 10 := by gcongr
  have h4 := h2 ▸ Real.exp_le_exp.2 h1
  have h5 : 81 / Real.exp 10 ≤ 81 / 1024 := by gcongr
  linarith

theorem ev_abs : {z : Fin 40 → X | ∃ α, (1 / 2 : ℝ) <
      |∫ x, Q α x ∂P - (1 / ((40 : ℕ) : ℝ)) * ∑ i, Q α (z i)|} = Set.univ := by
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
  obtain ⟨a, ha⟩ := dev_eq_one (by norm_num) z
  exact ⟨a, by rw [ha]; norm_num⟩

theorem ev_rel : {z : Fin 60 → X | ∃ α, 0 < ∫ x, Qc α x ∂P ∧ (9 / 10 : ℝ) <
      (∫ x, Qc α x ∂P - (1 / ((60 : ℕ) : ℝ)) * ∑ i, Qc α (z i)) / Real.sqrt (∫ x, Qc α x ∂P)} =
      Set.univ := by
  ext z
  simp only [rel_eq, Qc_int, zero_lt_one, true_and, Set.mem_setOf_eq, Set.mem_univ, iff_true]
  obtain ⟨a, ha⟩ := rel_eq_one (by norm_num) z
  exact ⟨a, by rw [ha]; norm_num⟩


/-! ## Level indicators of the threshold class with `A = 0`, `B = 1` -/

theorem level_eq (p : X × Set.Ioo (0 : ℝ) 1) (z : X) :
    NatureSLT.Bounds.levelIndicators Q 0 1 p z = Q p.1 z := by
  unfold NatureSLT.Bounds.levelIndicators NatureSLT.Bounds.step
  have h0 := p.2.2.1; have h1 := p.2.2.2
  rcases Q01 p.1 z with h | h <;> rw [h]
  · rw [if_neg (by linarith)]
  · rw [if_pos (by linarith)]

theorem numSep_level {n : ℕ} (w : Fin n → X) :
    NatureSLT.Bounds.numSeparations (NatureSLT.Bounds.levelIndicators Q 0 1) w =
      NatureSLT.Bounds.numSeparations Q w := by
  unfold NatureSLT.Bounds.numSeparations
  congr 1
  ext v
  simp only [Set.mem_range, level_eq]
  constructor
  · rintro ⟨p, rfl⟩; exact ⟨p.1, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(a, ⟨1 / 2, by norm_num, by norm_num⟩), rfl⟩

end NSLTCex


theorem NSLTCex.event_empty :
    {z : Fin 10 → NSLTCex.X | ∀ α, ∫ x, NSLTCex.Q α x ∂NSLTCex.P ≤
        (1 / ((10 : ℕ) : ℝ)) * ∑ i, NSLTCex.Q α (z i) + (1 - 0) / 2 * Real.sqrt
          (4 * (NatureSLT.Bounds.growthFunction (NatureSLT.Bounds.levelIndicators NSLTCex.Q 0 1)
            (2 * 10) - Real.log ((1 / 2 : ℝ) / 4)) / ((10 : ℕ) : ℝ)) ∧
      (1 / ((10 : ℕ) : ℝ)) * ∑ i, NSLTCex.Q α (z i) - (1 - 0) / 2 * Real.sqrt
          (4 * (NatureSLT.Bounds.growthFunction (NatureSLT.Bounds.levelIndicators NSLTCex.Q 0 1)
            (2 * 10) - Real.log ((1 / 2 : ℝ) / 4)) / ((10 : ℕ) : ℝ)) ≤ ∫ x, NSLTCex.Q α x ∂NSLTCex.P}
      = ∅ := by
  have hG : NatureSLT.Bounds.growthFunction (NatureSLT.Bounds.levelIndicators NSLTCex.Q 0 1) (2 * 10)
      ≤ Real.log 21 := by
    unfold NatureSLT.Bounds.growthFunction
    simp only [NSLTCex.numSep_level]
    have := NSLTCex.growth_le (2 * 10)
    unfold NatureSLT.Bounds.growthFunction at this
    norm_num at this ⊢; exact this
  set E := 4 * (NatureSLT.Bounds.growthFunction (NatureSLT.Bounds.levelIndicators NSLTCex.Q 0 1)
            (2 * 10) - Real.log ((1 / 2 : ℝ) / 4)) / ((10 : ℕ) : ℝ) with hE
  have hE4 : E < 4 := by
    have hl : Real.log ((1 / 2 : ℝ) / 4) = - Real.log 8 := by
      rw [show (1 / 2 : ℝ) / 4 = (8 : ℝ)⁻¹ by norm_num, Real.log_inv]
    have h168 : Real.log 21 + Real.log 8 < 10 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h2' : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc (21 * 8 : ℝ) < 2 ^ 10 := by norm_num
        _ ≤ Real.exp 1 ^ 10 := by gcongr
    rw [hE, hl]; push_cast
    rw [div_lt_iff₀ (by norm_num)]
    linarith
  have hs : Real.sqrt E < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rcases le_or_gt E 0 with h | h
    · rw [Real.sqrt_eq_zero'.2 h]; positivity
    · exact Real.sqrt_lt_sqrt h.le hE4
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall]
  obtain ⟨a, ha⟩ := NSLTCex.exists_above (by norm_num) z
  refine ⟨a, fun h => ?_⟩
  have h2 := h.2
  have : ∀ i, NSLTCex.Q a (z i) = 1 := fun i => by simp [NSLTCex.Q, ha i]
  rw [NSLTCex.Q_int] at h2
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
  norm_num at h2
  linarith

open NatureSLT.Bounds in
theorem solution : ¬ (∀ {Z Λ : Type} [MeasurableSpace Z] (F : Measure Z) [IsProbabilityMeasure F]
    (Q : Λ → Z → ℝ) (A B : ℝ) (hAB : A < B) (hQA : ∀ α z, A ≤ Q α z) (hQB : ∀ α z, Q α z ≤ B)
    (hQmeas : ∀ α, Measurable (Q α))
    (ℓ : ℕ) (hℓ : 0 < ℓ)
    (hdev : ∀ t : ℝ, MeasurableSet
      {z : Fin ℓ → Z | ∃ α, t < |∫ x, Q α x ∂F - (1 / (ℓ : ℝ)) * ∑ i, Q α (z i)|})
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1),
    let 𝓔 : ℝ := 4 * (growthFunction (levelIndicators Q A B) (2 * ℓ) - Real.log (η / 4)) / ℓ
    ENNReal.ofReal (1 - η) ≤ (Measure.pi fun _ : Fin ℓ => F)
        {z | ∀ α, ∫ x, Q α x ∂F ≤ (1 / (ℓ : ℝ)) * ∑ i, Q α (z i) + (B - A) / 2 * Real.sqrt 𝓔 ∧
          (1 / (ℓ : ℝ)) * ∑ i, Q α (z i) - (B - A) / 2 * Real.sqrt 𝓔 ≤ ∫ x, Q α x ∂F}) := by
  intro hall
  have h := hall (Z := NSLTCex.X) (Λ := NSLTCex.X) NSLTCex.P NSLTCex.Q 0 1 (by norm_num)
    NSLTCex.Q_nonneg NSLTCex.Q_le_one NSLTCex.Q_meas
    10 (by norm_num) (NSLTCex.dev_meas (by norm_num)) (1 / 2) (by norm_num) (by norm_num)
  simp only at h
  rw [NSLTCex.event_empty, measure_empty] at h
  have : (0 : ENNReal) < ENNReal.ofReal (1 - 1 / 2) := ENNReal.ofReal_pos.2 (by norm_num)
  exact absurd h (not_le.2 this)
