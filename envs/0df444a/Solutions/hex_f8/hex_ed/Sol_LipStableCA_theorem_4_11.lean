-- Prove2me | solution 1 for LipStableCA.theorem_4_11
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:33:03.18882+00:00
-- url     : https://prove2.me/submissions/f2de4c24-5549-4a27-9a44-9c8441166165

import Definitions.hex_64.hex_42.Def_LipStableCA_discountIndex
import Definitions.hex_3a.hex_25.Def_LipStableCA_IsLipschitz

open LipStableCA

open MeasureTheory ComplementFreeCA.CFRounding

local instance unit_prob : IsProbabilityMeasure unitLaw := by
  constructor
  simp [unitLaw,Real.volume_Icc]

local instance discount_prob (n m : ℕ) : IsProbabilityMeasure (discountMeasure n m) := by
  unfold discountMeasure; infer_instance

local instance dseed_prob (n m : ℕ) : IsProbabilityMeasure (discountSeedMeasure n m) := by
  unfold discountSeedMeasure; infer_instance

private theorem coord_law {n m : ℕ} (i : Fin n) (B : Finset (Fin m)) :
    MeasurePreserving (fun U => U i B) (discountMeasure n m) unitLaw :=
  (measurePreserving_eval (fun _ => unitLaw) B).comp
    (measurePreserving_eval (fun _ => Measure.pi (fun _ : Finset (Fin m) => unitLaw)) i)

private theorem unit_ae : ∀ᵐ x ∂unitLaw, x ∈ Set.Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

private theorem disc_support (n m : ℕ) : ∀ᵐ U ∂discountMeasure n m, ∀ j B, U j B ∈ Set.Icc (0 : ℝ) 1 := by
  apply ae_all_iff.mpr; intro j
  apply ae_all_iff.mpr; intro B
  exact (coord_law j B).quasiMeasurePreserving.ae unit_ae

private theorem disc_bound {n m : ℕ} {ϵ : ℝ} (h0 : 0 < ϵ) (U : Fin n → Finset (Fin m) → ℝ)
    (hU : ∀ j B, U j B ∈ Set.Icc (0 : ℝ) 1) (j : Fin n) (B : Finset (Fin m)) :
    discount ϵ U j B ∈ Set.Icc (1-ϵ) 1 := by
  unfold discount
  split
  · exact ⟨by linarith,le_rfl⟩
  have hu := hU j B
  have h := Real.rpow_le_one hu.1 hu.2 (by positivity : 0 ≤ 1 / (m : ℝ))
  have hn := Real.rpow_nonneg hu.1 (1 / (m : ℝ))
  exact ⟨by nlinarith,by nlinarith⟩

private theorem uniform_lt {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    unitLaw.real (Set.Iio x) = x := by
  have he : Set.Iio x ∩ Set.Icc (0:ℝ) 1 = Set.Ico 0 x := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    constructor
    · exact fun h => ⟨h.2.1,h.1⟩
    · exact fun h => ⟨h.2,h.1,h.2.le.trans hx.2⟩
  rw [measureReal_def,unitLaw,Measure.restrict_apply measurableSet_Iio,he,Real.volume_Ico,
    sub_zero,ENNReal.toReal_ofReal hx.1]

private noncomputable def ra (m : ℕ) (ϵ x : ℝ) := 1 - ϵ * x ^ (1 / (m : ℝ))

private theorem ra_meas (m : ℕ) (ϵ : ℝ) : Measurable (ra m ϵ) := by unfold ra; fun_prop

private theorem ra_mem {m : ℕ} {ϵ x : ℝ} (h0 : 0 < ϵ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ra m ϵ x ∈ Set.Icc (1 - ϵ) 1 := by
  unfold ra
  have h := Real.rpow_le_one hx.1 hx.2 (by positivity : 0 ≤ 1 / (m : ℝ))
  have hn := Real.rpow_nonneg hx.1 (1 / (m : ℝ))
  exact ⟨by nlinarith, by nlinarith⟩

private theorem root_pow {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / (m : ℝ))) ^ m = x := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx,div_mul_cancel₀ _ hp.ne',Real.rpow_one]

private theorem real_mono_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {A B : Set Ω} (h : ∀ᵐ x ∂μ, x ∈ A → x ∈ B) : μ.real A ≤ μ.real B :=
  ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae h)

private theorem real_coord {n m : ℕ} (ϵ : ℝ) (i : Fin n) {B : Finset (Fin m)} (hB : B ≠ ∅)
    (s : Set ℝ) (hs : MeasurableSet s) :
    (discountMeasure n m).real ((fun U => discount ϵ U i B) ⁻¹' s) = unitLaw.real ((ra m ϵ) ⁻¹' s) := by
  rw [measureReal_def,measureReal_def,← (coord_law i B).map_eq,
    Measure.map_apply (coord_law i B).measurable ((ra_meas _ _) hs)]
  simp only [discount,if_neg hB,Set.preimage_preimage,Function.comp_def,ra]

private theorem ra_tail {m : ℕ} (hm : 1 ≤ m) {ϵ b : ℝ} (h0 : 0 < ϵ) (hb : b ∈ Set.Icc (1-ϵ) 1) :
    unitLaw.real {x | b < ra m ϵ x} = ((1-b)/ϵ)^m := by
  let r := (1-b)/ϵ
  have hr : 0 ≤ r := div_nonneg (by linarith [hb.2]) h0.le
  have hu : r ≤ 1 := (div_le_one h0).mpr (by linarith [hb.1])
  have he : {x | b < ra m ϵ x} =ᵐ[unitLaw] Set.Iio (r ^ m) := by
    filter_upwards [unit_ae] with x hx
    apply propext
    change b < ra m ϵ x ↔ x < r ^ m
    have hn := Real.rpow_nonneg hx.1 (1/(m : ℝ))
    have ho : b < ra m ϵ x ↔ x ^ (1/(m : ℝ)) < r := by
      unfold ra r; rw [lt_div_iff₀ h0]; constructor <;> intro h <;> linarith
    rw [ho]
    constructor
    · intro h
      exact (root_pow hm hx.1) ▸ pow_lt_pow_left₀ h hn (by omega : m ≠ 0)
    · intro h
      by_contra! hn'
      have hp := pow_le_pow_left₀ hr hn' m
      rw [root_pow hm hx.1] at hp
      exact (not_le.mpr h) hp
  rw [measureReal_congr he]
  exact uniform_lt ⟨pow_nonneg hr _,pow_le_one₀ hr hu⟩

private theorem pow_gap {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (m : ℕ) :
    x^m - y^m ≤ (m : ℝ) * (x-y) * x^(m-1) := by
  have hx := hy.trans hxy
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.succ_sub_one]
    induction m with
    | zero => simp
    | succ k ih =>
      have h := mul_le_mul_of_nonneg_left ih hx
      have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hxy (k+1)) (sub_nonneg.mpr hxy)
      push_cast at h ⊢
      simp only [pow_succ] at h hh ⊢
      linarith

private theorem pow_exponent {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 ≤ r) :
    (r ^ m) ^ (1 - 1 / (m : ℝ)) = r ^ (m-1) := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Real.rpow_natCast r m,← Real.rpow_mul hr, ← Real.rpow_natCast r (m-1),Nat.cast_sub hm, Nat.cast_one]
  congr 1
  field_simp
  <;> ring

private theorem exp_shift {a b η : ℝ} (ha : a ≤ 1) (h : a ≤ Real.exp η * b) (hη : 0 ≤ η) : a - b ≤ η := by
  by_cases hx : a < 0
  · by_cases hb : b < 0
    · have he : 1 ≤ Real.exp η := Real.one_le_exp hη
      nlinarith
    · linarith
  have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos (-η)).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,one_mul] at hh
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-η)) (not_lt.mp hx)]

private theorem ra_window {m : ℕ} (hm : 1 ≤ m) {ϵ : ℝ} (h0 : 0 < ϵ) (b η : ℝ) (hη : 0 ≤ η) :
    unitLaw.real {x | b ≤ ra m ϵ x ∧ ra m ϵ x ≤ Real.exp η * b} ≤
      (m : ℝ) / ϵ * η * (unitLaw.real {x | b < ra m ϵ x}) ^ (1-1/(m : ℝ)) := by
  by_cases hb : b ≤ 1
  · let r := min 1 ((1-b)/ϵ)
    let l := max 0 (r-η/ϵ)
    have hr : 0 ≤ r := le_min zero_le_one (div_nonneg (sub_nonneg.mpr hb) h0.le)
    have hl : 0 ≤ l := le_max_left _ _
    have hlr : l ≤ r := max_le hr (sub_le_self _ (div_nonneg hη h0.le))
    have hpow : r^m ≤ unitLaw.real {x | b < ra m ϵ x} := by
      let c := max b (1-ϵ)
      have hc : c ∈ Set.Icc (1-ϵ) 1 := ⟨le_max_right _ _,max_le hb (by linarith)⟩
      have he : r = (1-c)/ϵ := by
        rcases le_total b (1-ϵ) with h|h
        · unfold r c
          rw [max_eq_right h, min_eq_left ((one_le_div h0).mpr (by linarith))]
          field_simp; ring
        · unfold r c
          rw [max_eq_left h,min_eq_right ((div_le_one h0).mpr (by linarith))]
      rw [he,← ra_tail hm h0 hc]
      refine measureReal_mono ?_
      intro x hx
      exact (le_max_left b (1-ϵ)).trans_lt (show c < ra m ϵ x from hx)
    have hwin : unitLaw.real {x | b ≤ ra m ϵ x ∧ ra m ϵ x ≤ Real.exp η * b} ≤ r^m-l^m := by
      have hm' : l^m ≤ r^m := pow_le_pow_left₀ hl hlr m
      have hmeasure : volume.real (Set.Icc (l^m) (r^m)) = r^m-l^m := by
        rw [measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hm')]
      rw [← hmeasure]
      apply le_trans _ (show unitLaw.real (Set.Icc (l^m) (r^m)) ≤ _ from
        ENNReal.toReal_mono (by simp [Real.volume_Icc]) (Measure.restrict_le_self _))
      apply real_mono_ae
      filter_upwards [unit_ae] with x hx
      rintro ⟨ha,hb'⟩
      have h₀ := Real.rpow_nonneg hx.1 (1/(m : ℝ))
      have h₁ := Real.rpow_le_one hx.1 hx.2 (by positivity : 0 ≤ 1 / (m : ℝ))
      have h₂ := exp_shift (ra_mem (m := m) h0 hx).2 hb' hη
      unfold ra at ha h₂
      have hu : x^(1/(m : ℝ)) ≤ r := le_min h₁ ((le_div_iff₀ h0).mpr (by linarith))
      have hd : l ≤ x^(1/(m : ℝ)) := by
        apply max_le h₀
        rw [sub_le_iff_le_add]
        apply (min_le_right _ _).trans
        rw [div_le_iff₀ h0,add_mul,div_mul_cancel₀ _ h0.ne']
        linarith
      have h3 := pow_le_pow_left₀ hl hd m
      have h4 := pow_le_pow_left₀ h₀ hu m
      rw [root_pow hm hx.1] at h3 h4
      exact ⟨h3,h4⟩
    have he : 0 ≤ 1-1/(m : ℝ) := sub_nonneg.mpr
      ((div_le_one (by exact_mod_cast hm : 0 < (m : ℝ))).mpr (by exact_mod_cast hm))
    have ht : r^(m-1) ≤ (unitLaw.real {x | b < ra m ϵ x})^(1-1/(m:ℝ)) := by
      rw [← pow_exponent hm hr]
      exact Real.rpow_le_rpow (by positivity) hpow he
    refine hwin.trans ((pow_gap hl hlr m).trans (mul_le_mul ?_ ht (by positivity) (by positivity)))
    rw [div_mul_eq_mul_div,le_div_iff₀ h0]
    have h : r-l ≤ η/ϵ := by unfold l; linarith [le_max_right (0:ℝ) (r-η/ϵ)]
    have := mul_le_mul_of_nonneg_left ((le_div_iff₀ h0).mp h) (Nat.cast_nonneg (α := ℝ) m)
    linarith
  · have hn : unitLaw.real {x | b ≤ ra m ϵ x ∧ ra m ϵ x ≤ Real.exp η * b} ≤ unitLaw.real ∅ := by
      apply real_mono_ae
      filter_upwards [unit_ae] with x hx
      exact fun h => (hb (h.1.trans (ra_mem h0 hx).2)).elim
    rw [measureReal_empty] at hn
    exact hn.trans (by positivity)

private theorem first_spec {α : Type*} (ord : LinearOrder α) (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) : firstMaximizerOn ord s hs f ∈ s ∧
    (∀ b ∈ s, f b ≤ f (firstMaximizerOn ord s hs f)) ∧
    (∀ b ∈ s, (∀ c ∈ s, f c ≤ f b) → ord.le (firstMaximizerOn ord s hs f) b) := by
  classical
  letI := ord
  let D := s.filter fun a => ∀ b ∈ s, f b ≤ f a
  have hd : D.Nonempty := by
    obtain ⟨a,ha,hh⟩ := Finset.exists_max_image s f hs
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,hh⟩⟩
  have hx := Finset.mem_filter.mp (D.min'_mem hd)
  refine ⟨hx.1,hx.2,?_⟩
  intro b hb hh
  exact D.min'_le b (Finset.mem_filter.mpr ⟨hb,hh⟩)

private theorem sel_opt {n m : ℕ} (ord : LinearOrder (Alloc n m)) (a : Fin n → Finset (Fin m) → ℝ)
    (u : Profile n m) : (∀ T, discountedWelfare a u T ≤ discountedWelfare a u (selected ord a u)) ∧
    ∀ T, (∀ T', discountedWelfare a u T' ≤ discountedWelfare a u T) → ord.le (selected ord a u) T := by
  have h := first_spec ord Finset.univ Finset.univ_nonempty (discountedWelfare a u)
  exact ⟨fun T => h.2.1 T (Finset.mem_univ _),fun T ht => h.2.2 T (Finset.mem_univ _) (fun U _ => ht U)⟩

private theorem disc_split {n m : ℕ} (a : Fin n → Finset (Fin m) → ℝ) (u : Profile n m)
    (T : Alloc n m) (i : Fin n) :
    discountedWelfare a u T = othersDiscounted a u i T + a i (T.1 i) * u i (T.1 i) := by
  unfold discountedWelfare othersDiscounted
  exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm

private theorem disc_rest {n m : ℕ} (a : Fin n → Finset (Fin m) → ℝ) {u v : Profile n m}
    (i : Fin n) (he : ∀ j, j ≠ i → u j = v j) : othersDiscounted a u i = othersDiscounted a v i := by
  funext T
  apply Finset.sum_congr rfl
  intro j hj
  rw [he j (Finset.mem_erase.mp hj).1]

open MeasureTheory

private theorem measurable_cases {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [Finite A] [MeasurableSingletonClass A] {S : Ω → A} (hs : Measurable S) (f : Ω → A → B)
    (hf : ∀ a, Measurable (fun ω => f ω a)) : Measurable (fun ω => f ω (S ω)) := by
  intro U hU
  have he : (fun ω => f ω (S ω)) ⁻¹' U = ⋃ a, S ⁻¹' {a} ∩ (fun ω => f ω a) ⁻¹' U := by
    ext ω
    simp
  rw [he]
  exact MeasurableSet.iUnion fun a => (hs (measurableSet_singleton a)).inter (hf a hU)

private theorem meas_first {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [Finite A]
    (ord : LinearOrder A) (s : Finset A) (hs : s.Nonempty) (f : Ω → A → ℝ)
    (hf : ∀ a, Measurable fun ω => f ω a) : Measurable fun ω => firstMaximizerOn ord s hs (f ω) := by
  classical
  letI := ord
  let w := fun ω => firstMaximizerOn ord s hs (f ω)
  have hw := fun ω => first_spec ord s hs (f ω)
  apply measurable_to_countable
  intro y
  have he : w ⁻¹' {w y} = ⋂ b : ↥s, {ω | f ω b ≤ f ω (w y)} ∩
      {ω | b.val < w y → f ω b < f ω (w y)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro h b
      rw [← h]
      refine ⟨(hw ω).2.1 _ b.property,?_⟩
      intro hb
      by_contra! hge
      exact (not_le.mpr hb) ((hw ω).2.2 _ b.property (fun c hc => ((hw ω).2.1 c hc).trans hge))
    · intro h
      have hle : w ω ≤ w y := (hw ω).2.2 _ (hw y).1 (fun c hc => (h ⟨c,hc⟩).1)
      apply le_antisymm hle
      by_contra! hlt
      exact not_lt_of_ge ((hw ω).2.1 _ (hw y).1) ((h ⟨w ω,(hw ω).1⟩).2 hlt)
  change MeasurableSet (w ⁻¹' {w y})
  rw [he]
  apply MeasurableSet.iInter; intro b
  apply (measurableSet_le (hf b.val) (hf (w y))).inter
  by_cases h : b.val < w y
  · simp only [h,true_implies]
    exact measurableSet_lt (hf b.val) (hf (w y))
  · simp [h]

private theorem measurable_discount {n m : ℕ} (ϵ : ℝ) (i : Fin n) (B : Finset (Fin m)) :
    Measurable (fun U => discount ϵ U i B) := by
  unfold discount
  by_cases h : B = ∅
  · simp [h]
  simp only [if_neg h]
  fun_prop

private theorem measurable_selected {n m : ℕ} (ord : LinearOrder (Alloc n m)) (ϵ : ℝ) (v : Profile n m) :
    Measurable (fun U => selected ord (discount ϵ U) v) := by
  apply meas_first ord Finset.univ Finset.univ_nonempty (fun U => discountedWelfare (discount ϵ U) v)
  intro T
  apply Finset.measurable_sum
  exact fun i _ => (measurable_discount ϵ i _).mul measurable_const

private theorem resample {I A : Type} [Fintype I] [DecidableEq I] [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (i : I) :
    MeasurePreserving (fun p : (I → A) × A => Function.update p.1 i p.2)
      ((Measure.pi fun _ : I => μ).prod μ) (Measure.pi fun _ : I => μ) := by
  let f := fun p : (I → A) × A => Function.update p.1 i p.2
  have hf : Measurable f := by
    apply measurable_pi_lambda; intro j
    by_cases h : j = i
    · simp [f,h]; exact measurable_snd
    · simp [f,h]; exact (measurable_pi_apply j).comp measurable_fst
  refine ⟨hf,Eq.symm (Measure.pi_eq ?_)⟩
  intro s hs
  let t := Function.update s i Set.univ
  have he : f ⁻¹' Set.univ.pi s = (Set.univ.pi t) ×ˢ s i := by
    ext p
    change (∀ j ∈ Set.univ, Function.update p.1 i p.2 j ∈ s j) ↔ (∀ j ∈ Set.univ,p.1 j ∈ t j) ∧ p.2 ∈ s i
    constructor
    · intro h
      refine ⟨?_,by simpa using h i (Set.mem_univ _)⟩
      intro j _
      by_cases hj : j = i
      · simp [t,hj]
      · simpa [t,hj] using h j (Set.mem_univ _)
    · rintro ⟨h,h'⟩ j _
      by_cases hj : j = i
      · subst j; simpa using h'
      · simpa [t,hj] using h j (Set.mem_univ _)
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs), he,Measure.prod_prod,Measure.pi_pi]
  rw [← Finset.prod_erase_mul Finset.univ (fun j => μ (t j)) (Finset.mem_univ i),
      ← Finset.prod_erase_mul Finset.univ (fun j => μ (s j)) (Finset.mem_univ i)]
  have hh : μ (t i) = 1 := by simp [t]
  rw [hh,mul_one]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp [t,(Finset.mem_erase.mp hj).1]

private theorem cond_mass {Ω X A : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace A]
    {μ : Measure Ω} {ν : Measure X} {ρ : Measure A} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω × X → A} (hf : MeasurePreserving f (μ.prod ν) ρ) {E : Set A} (he : MeasurableSet E) :
    Integrable (fun ω => ν.real {x | f (ω,x) ∈ E}) μ ∧
      ρ.real E = ∫ ω, ν.real {x | f (ω,x) ∈ E} ∂μ := by
  let D := f ⁻¹' E
  have hd : MeasurableSet D := hf.measurable he
  have hi := (integrable_const (μ := μ.prod ν) (1:ℝ)).indicator hd
  have hx : (fun ω => ∫ x, D.indicator (fun _ => (1:ℝ)) (ω,x) ∂ν) =
      (fun ω => ν.real {x | f (ω,x) ∈ E}) := by
    funext ω
    exact integral_indicator_one (μ := ν) (measurable_prodMk_left hd)
  refine ⟨hx ▸ hi.integral_prod_left,?_⟩
  rw [← hx, ← integral_prod _ hi, integral_indicator_const _ hd,smul_eq_mul,mul_one,
    measureReal_def,measureReal_def]
  exact congrArg ENNReal.toReal (hf.measure_preimage he.nullMeasurableSet).symm

private theorem conditional_bound {Ω X A : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace A]
    {μ : Measure Ω} {ν : Measure X} {ρ : Measure A} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω × X → A} (hf : MeasurePreserving f (μ.prod ν) ρ) {E G : Set A} (he : MeasurableSet E)
    (hg : MeasurableSet G) {p c : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hc : 0 ≤ c)
    (h : ∀ᵐ ω ∂μ, ν.real {x | f (ω,x) ∈ E} ≤ c * (ν.real {x | f (ω,x) ∈ G}) ^ p) :
    ρ.real E ≤ c * (ρ.real G)^p := by
  obtain ⟨hi,hi'⟩ := cond_mass hf he
  obtain ⟨hj,hj'⟩ := cond_mass hf hg
  let g := fun ω => ν.real {x | f (ω,x) ∈ G}
  have hm : Integrable (fun ω => g ω ^ p) μ := by
    apply (integrable_const (1 : ℝ)).mono'
    · exact (Real.continuous_rpow_const hp.1).comp_aestronglyMeasurable hj.aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro ω
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg measureReal_nonneg _)]
      exact Real.rpow_le_one measureReal_nonneg measureReal_le_one hp.1
  rw [hi',hj']
  apply (integral_mono_ae hi (hm.const_mul c) h).trans
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hc
  exact (Real.concaveOn_rpow hp.1 hp.2).le_map_integral
    (Real.continuous_rpow_const hp.1).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun _ => measureReal_nonneg) hj hm

private theorem nonneg_val {m : ℕ} {v : Finset (Fin m) → ℝ} (hv : IsValuation v) (B : Finset (Fin m)) :
    0 ≤ v B := by
  have h := hv.2 ∅ B (Finset.empty_subset _)
  rwa [hv.1] at h

private theorem change_mono {n m : ℕ} (ord : LinearOrder (Alloc n m)) (i : Fin n) (u z : Profile n m)
    (he : ∀ j, j ≠ i → u j = z j) (hle : ∀ B, u i B ≤ z i B) (a : Fin n → Finset (Fin m) → ℝ)
    (ha : ∀ B, 0 ≤ a i B) (hne : selected ord a u ≠ selected ord a z) :
    u i ((selected ord a z).1 i) < z i ((selected ord a z).1 i) := by
  by_contra! h
  let S := selected ord a u
  let T := selected ord a z
  have hst : discountedWelfare a u S ≤ discountedWelfare a z S := by
    rw [disc_split a u S i,disc_split a z S i,disc_rest a i he]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hle _) (ha _)) _
  have ht : discountedWelfare a z T ≤ discountedWelfare a u T := by
    rw [disc_split a u T i,disc_split a z T i,disc_rest a i he]
    exact add_le_add_right (mul_le_mul_of_nonneg_left h (ha _)) _
  have h₁ := (sel_opt ord a z).1 S
  have h₂ := (sel_opt ord a u).1 T
  letI := ord
  apply hne
  exact le_antisymm ((sel_opt ord a u).2 T (fun X => ((sel_opt ord a u).1 X).trans (hst.trans (h₁.trans ht))))
    ((sel_opt ord a z).2 S (fun X => ((sel_opt ord a z).1 X).trans (ht.trans (h₂.trans hst))))

private noncomputable def redo {n m : ℕ} (i : Fin n) (B : Finset (Fin m))
    (U : Fin n → Finset (Fin m) → ℝ) (W : Finset (Fin m) → ℝ) (x : ℝ) :=
  Function.update U i (Function.update W B x)

private theorem redo_law {n m : ℕ} (i : Fin n) (B : Finset (Fin m)) :
    MeasurePreserving (fun p => redo i B p.1.1 p.1.2 p.2)
      (((discountMeasure n m).prod (Measure.pi fun _ : Finset (Fin m) => unitLaw)).prod unitLaw)
      (discountMeasure n m) := by
  let ν := Measure.pi fun _ : Finset (Fin m) => unitLaw
  exact (resample ν i).comp (((MeasurePreserving.id (discountMeasure n m)).prod
    (resample unitLaw B)).comp (measurePreserving_prodAssoc (discountMeasure n m) ν unitLaw))

private theorem redo_nonneg {n m : ℕ} {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ < 1) (i : Fin n) (B : Finset (Fin m))
    (U : Fin n → Finset (Fin m) → ℝ) (W : Finset (Fin m) → ℝ) (hW : ∀ C, W C ∈ Set.Icc (0:ℝ) 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (C : Finset (Fin m)) : 0 ≤ discount ϵ (redo i B U W x) i C := by
  by_cases hc : C = ∅
  · simp [discount,hc]
  have h : (redo i B U W x) i C ∈ Set.Icc (0:ℝ) 1 := by
    by_cases he : C = B
    · simpa [redo,he] using hx
    · simpa [redo,he] using hW C
  rw [discount,if_neg hc]
  exact (sub_pos.mpr h1).le.trans (ra_mem (m := m) h0 h).1

private theorem win_compare {n m : ℕ} {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ < 1)
    (ord : LinearOrder (Alloc n m)) (i : Fin n) (u z : Profile n m) (he : ∀ j, j ≠ i → u j = z j)
    (hle : ∀ B, u i B ≤ z i B) (B : Finset (Fin m)) (hB : B ≠ ∅) (hu : 0 < u i B)
    (U : Fin n → Finset (Fin m) → ℝ) (W : Finset (Fin m) → ℝ) (hW : ∀ C, W C ∈ Set.Icc (0:ℝ) 1) :
    ∃ b : ℝ, ∀ x ∈ Set.Icc (0:ℝ) 1,
      let a := discount ϵ (redo i B U W x)
      (b < ra m ϵ x → (selected ord a z).1 i = B) ∧
      ((selected ord a z).1 i = B → (selected ord a u).1 i ≠ B →
        b ≤ ra m ϵ x ∧ ra m ϵ x ≤ z i B / u i B * b) := by
  classical
  let a := fun x => discount ϵ (redo i B U W x)
  let f := othersDiscounted (a 0) z i
  let g := discountedWelfare (a 0) z
  let F := Finset.univ.filter (fun T : Alloc n m => T.1 i = B)
  let G := Finset.univ.filter (fun T : Alloc n m => T.1 i ≠ B)
  have hF : F.Nonempty := ⟨Alloc.single i B, Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    change (if i = i then B else ∅) = B; simp⟩⟩
  have hG : G.Nonempty := ⟨Alloc.empty n m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm hB⟩⟩
  obtain ⟨P,hP,hp⟩ := Finset.exists_max_image F f hF
  obtain ⟨Q,hQ,hq⟩ := Finset.exists_max_image G g hG
  have hpB := (Finset.mem_filter.mp hP).2
  have hqB := (Finset.mem_filter.mp hQ).2
  have hz : 0 < z i B := hu.trans_le (hle B)
  refine ⟨(g Q - f P) / z i B, ?_⟩
  intro x hx
  let T := selected ord (a x) z
  let S := selected ord (a x) u
  have hrest : ∀ R, othersDiscounted (a x) z i R = f R := by
    intro R
    apply Finset.sum_congr rfl
    intro j hj
    simp only [a,discount,redo,Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hBz : ∀ R : Alloc n m, R.1 i = B → discountedWelfare (a x) z R = f R + ra m ϵ x * z i B := by
    intro R hR
    rw [disc_split _ _ _ i,hrest,hR]
    simp [a,discount,hB,redo,ra]
  have hNz : ∀ R : Alloc n m, R.1 i ≠ B → discountedWelfare (a x) z R = g R := by
    intro R hR
    unfold g
    rw [disc_split _ _ _ i,hrest,disc_split (a 0) _ _ i]
    unfold f
    simp only [a,discount,redo,Function.update_self,Function.update_of_ne hR]
  have hTu : discountedWelfare (a x) u P = f P + ra m ϵ x * u i B := by
    rw [disc_split _ _ _ i,disc_rest _ i he,hrest,hpB]
    simp [a,discount,hB,redo,ra]
  have hSz : discountedWelfare (a x) u S ≤ discountedWelfare (a x) z S := by
    rw [disc_split _ u _ i,disc_split _ z _ i,disc_rest _ i he]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hle _) (redo_nonneg h0 h1 i B U W hW hx _)) _
  have hs := (sel_opt ord (a x) u).1 P
  have ht := (sel_opt ord (a x) z).1 Q
  have ht' := (sel_opt ord (a x) z).1 P
  change discountedWelfare (a x) u P ≤ discountedWelfare (a x) u S at hs
  change discountedWelfare (a x) z Q ≤ discountedWelfare (a x) z T at ht
  change discountedWelfare (a x) z P ≤ discountedWelfare (a x) z T at ht'
  rw [hNz Q hqB] at ht
  rw [hBz P hpB] at ht'
  constructor
  · intro hb
    by_contra hn
    rw [hNz T hn] at ht'
    have h := hq T (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    rw [div_lt_iff₀ hz] at hb
    linarith
  · intro hT hS
    rw [hBz T hT] at ht
    rw [hTu] at hs
    rw [hNz S hS] at hSz
    have hf := hp T (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT⟩)
    have hg := hq S (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS⟩)
    constructor
    · exact (div_le_iff₀ hz).mpr (by linarith)
    · rw [show z i B / u i B * ((g Q-f P) / z i B) = (g Q-f P) / u i B by field_simp]
      exact (le_div_iff₀ hu).mpr (by linarith)

private theorem win_bound {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Alloc n m)) {ϵ : ℝ}
    (h0 : 0 < ϵ) (h1 : ϵ < 1) (i : Fin n) (u z : Profile n m) (he : ∀ j, j ≠ i → u j = z j)
    (hle : ∀ B, u i B ≤ z i B) (B : Finset (Fin m)) (hB : B ≠ ∅) (hu : 0 < u i B) :
    (discountMeasure n m).real {U | (selected ord (discount ϵ U) z).1 i = B ∧ (selected ord (discount ϵ U) u).1 i ≠ B} ≤
    (m : ℝ) / ϵ * Real.log (z i B / u i B) *
      ((discountMeasure n m).real {U | (selected ord (discount ϵ U) z).1 i = B}) ^ (1-1/(m : ℝ)) := by
  have hη : 0 ≤ Real.log (z i B / u i B) := Real.log_nonneg ((one_le_div hu).mpr (hle B))
  have hpos : 0 ≤ 1-1/(m : ℝ) := sub_nonneg.mpr
    ((div_le_one (by exact_mod_cast hm : 0 < (m : ℝ))).mpr (by exact_mod_cast hm))
  have hset : ∀ w : Profile n m, MeasurableSet {U | (selected ord (discount ϵ U) w).1 i = B} :=
    fun w => measurable_selected ord ϵ w (Set.toFinite {T : Alloc n m | T.1 i = B}).measurableSet
  apply conditional_bound (redo_law i B) ((hset z).inter (hset u).compl) (hset z)
    ⟨hpos, sub_le_self _ (by positivity)⟩ (by positivity)
  have hw : ∀ᵐ W ∂(Measure.pi fun _ : Finset (Fin m) => unitLaw), ∀ C, W C ∈ Set.Icc (0:ℝ) 1 := by
    apply ae_all_iff.mpr; intro C
    exact (measurePreserving_eval (fun _ => unitLaw) C).quasiMeasurePreserving.ae unit_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hw] with p hp
  obtain ⟨b,hb⟩ := win_compare h0 h1 ord i u z he hle B hB hu p.1 p.2 hp
  apply le_trans _ ((ra_window hm h0 b _ hη).trans _)
  · apply real_mono_ae
    filter_upwards [unit_ae] with x hx
    intro h
    rw [Real.exp_log (div_pos (hu.trans_le (hle B)) hu)]
    exact (hb x hx).2 h.1 h.2
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow measureReal_nonneg _ hpos
    apply real_mono_ae
    filter_upwards [unit_ae] with x hx
    exact (hb x hx).1

private theorem claim_4_10 {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Alloc n m)) {ϵ : ℝ} (h0 : 0 < ϵ)
    (h1 : ϵ < 1) (i : Fin n) (v : Profile n m) (𝓑 : Finset (Finset (Fin m))) (u z : Profile n m)
    (hu : InPattern v i 𝓑 u) (hz : InPattern v i 𝓑 z) (hle : ∀ B, u i B ≤ z i B) :
    (discountMeasure n m).real
        {U | selectedIndex ord i 𝓑 (discount ϵ U) u ≠ selectedIndex ord i 𝓑 (discount ϵ U) z} ≤
      (m : ℝ) / ϵ * ∑ B ∈ 𝓑, Real.log (z i B / u i B) *
        ((discountMeasure n m).real {U | selectedIndex ord i 𝓑 (discount ϵ U) z = some B}) ^
          (1 - 1 / (m : ℝ)) := by
  let E := fun B => {U | (selected ord (discount ϵ U) z).1 i = B ∧ (selected ord (discount ϵ U) u).1 i ≠ B}
  have he : ∀ j, j ≠ i → u j = z j := fun j hj => (hu.2.1 j hj).trans (hz.2.1 j hj).symm
  rw [Finset.mul_sum]
  apply le_trans _ ((measureReal_biUnion_finset_le (μ := discountMeasure n m) 𝓑 E).trans _)
  · apply real_mono_ae
    filter_upwards [disc_support n m] with U hU
    intro hn
    let a := discount ϵ U
    have hneq : selected ord a u ≠ selected ord a z := fun h => hn (congrArg (allocIndex i 𝓑) h)
    have ha := fun C => (sub_pos.mpr h1).le.trans (disc_bound h0 U hU i C).1
    let B := (selected ord a z).1 i
    have hB : B ∈ 𝓑 := (hz.2.2 B).mp ((nonneg_val (hu.1 i) B).trans_lt
      (change_mono ord i u z he hle a ha hneq))
    refine Set.mem_iUnion.mpr ⟨B,Set.mem_iUnion.mpr ⟨hB,rfl,?_⟩⟩
    intro h
    apply hn
    unfold selectedIndex allocIndex
    rw [h]
  · apply Finset.sum_le_sum
    intro B hB
    have hp := (hu.2.2 B).mpr hB
    have hne : B ≠ ∅ := by
      intro h
      rw [h,(hu.1 i).1] at hp
      exact lt_irrefl _ hp
    rw [← mul_assoc]
    apply (win_bound hm ord h0 h1 i u z he hle B hne hp).trans
    apply mul_le_mul_of_nonneg_left
    · apply Real.rpow_le_rpow measureReal_nonneg
      · refine measureReal_mono ?_
        intro U h
        change (selected ord (discount ϵ U) z).1 i = B at h
        simp [selectedIndex,allocIndex,h,hB]
      · exact sub_nonneg.mpr ((div_le_one (by exact_mod_cast hm : 0 < (m : ℝ))).mpr (by exact_mod_cast hm))
    · exact mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hp).mpr (hle B)))

private theorem concave_sum {A : Type} (s : Finset A) (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hs : ∑ a ∈ s, p a ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    ∑ a ∈ s, (p a) ^ (1-1/(m : ℝ)) ≤ (s.card : ℝ) ^ (1/(m : ℝ)) := by
  by_cases hz : s = ∅
  · rw [hz, Finset.sum_empty]; positivity
  have hr : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hz)
  let r := (s.card : ℝ)
  let d := 1-1/(m : ℝ)
  have h0 : 0 ≤ d := sub_nonneg.mpr
    ((div_le_one (by exact_mod_cast hm : 0 < (m : ℝ))).mpr (by exact_mod_cast hm))
  have h1 : d ≤ 1 := sub_le_self _ (by positivity)
  have hrr : 0 < r := hr
  have ht : ∑ _a ∈ s, r⁻¹ = (1 : ℝ) := by
    rw [Finset.sum_const,nsmul_eq_mul]; exact mul_inv_cancel₀ hrr.ne'
  have hc := (Real.concaveOn_rpow h0 h1).le_map_sum (p := p) (fun _ _ => (inv_pos.mpr hrr).le) ht
    (fun a _ => hp a)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hc
  have hle := hc.trans (Real.rpow_le_rpow (mul_nonneg (inv_pos.mpr hrr).le
    (Finset.sum_nonneg (fun a _ => hp a))) (show r⁻¹ * ∑ a ∈ s, p a ≤ r⁻¹ by
      simpa using mul_le_mul_of_nonneg_left hs (inv_pos.mpr hrr).le) h0)
  apply le_of_mul_le_mul_left _ (inv_pos.mpr hrr)
  apply le_trans hle
  rw [Real.inv_rpow hrr.le,← Real.rpow_neg hrr.le,show -d = 1/(m:ℝ) - 1 by unfold d;ring,
    Real.rpow_sub hrr,Real.rpow_one, div_eq_mul_inv, mul_comm]

private theorem pattern_of_finite {n m : ℕ} (i : Fin n) (v w : Profile n m) (hv : IsProfile v)
    (hw : IsProfile w) (hδ : deltaI v w i ≠ ⊤) (B : Finset (Fin m)) :
    (0 < v i B ↔ 0 < w i B) ∧ (0 < v i B → |Real.log (v i B / w i B)| ≤ (deltaI v w i).toReal) := by
  by_cases hb : B = ∅
  · rw [hb,(hv i).1,(hw i).1]; simp
  have hd : ld (v i B) (w i B) ≤ deltaI v w i := le_iSup_of_le B (le_iSup_of_le hb le_rfl)
  have hf := ne_top_of_le_ne_top hδ hd
  by_cases h : v i B = 0 ∧ w i B = 0
  · simp [h.1,h.2]
  have hp : 0 < v i B ∧ 0 < w i B := by
    by_contra hn
    simp [ld,h,hn] at hf
  rw [ld,if_neg h,if_pos hp] at hd
  exact ⟨iff_of_true hp.1 hp.2,fun _ => by
    have he := ENNReal.toReal_mono hδ hd
    rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at he⟩

private theorem idx_sum {n m : ℕ} (ord : LinearOrder (Alloc n m)) (i : Fin n) (v : Profile n m)
    (𝓑 : Finset (Finset (Fin m))) (ϵ : ℝ) :
    (∑ B ∈ 𝓑, (discountMeasure n m).real {U | selectedIndex ord i 𝓑 (discount ϵ U) v = some B}) ≤ 1 := by
  let E := fun B => {U | selectedIndex ord i 𝓑 (discount ϵ U) v = some B}
  have hm : ∀ B ∈ 𝓑, MeasurableSet (E B) := fun B _ => measurable_selected ord ϵ v
    (Set.toFinite {T : Alloc n m | allocIndex i 𝓑 T = some B}).measurableSet
  have hd : Set.PairwiseDisjoint (𝓑 : Set _) E := by
    intro B _ C _ hne
    apply Set.disjoint_left.mpr
    intro U hB hC
    exact hne (Option.some.inj (Eq.trans (Eq.symm hB) hC))
  rw [← measureReal_biUnion_finset hd hm]
  exact measureReal_le_one

private theorem lemma_4_8 {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Alloc n m)) {ϵ : ℝ} (h0 : 0 < ϵ)
    (h1 : ϵ < 1) (i : Fin n) (v w : Profile n m) (hv : IsProfile v) (hw : IsProfile w)
    (hsame : ∀ h, h ≠ i → v h = w h) (hδ : deltaI v w i ≠ ⊤) :
    (discountMeasure n m).real
        {U | selectedIndex ord i (positiveBundles (v i)) (discount ϵ U) v ≠
          selectedIndex ord i (positiveBundles (v i)) (discount ϵ U) w} ≤
      (m : ℝ) * ((positiveBundles (v i)).card : ℝ) ^ (1 / (m : ℝ)) / ϵ * (deltaI v w i).toReal := by
  let D := positiveBundles (v i)
  let z : Profile n m := fun j B => max (v j B) (w j B)
  have hpat : ∀ B, 0 < v i B ↔ B ∈ D := fun B => by simp [D,positiveBundles]
  have hp := pattern_of_finite i v w hv hw hδ
  have hu : InPattern v i D v := ⟨hv,fun _ _ => rfl,hpat⟩
  have hw' : InPattern v i D w := ⟨hw,fun j hj => (hsame j hj).symm,fun B => (hp B).1.symm.trans (hpat B)⟩
  have hz : InPattern v i D z := by
    refine ⟨?_,?_,?_⟩
    · intro j
      refine ⟨?_,?_⟩
      · change max (v j ∅) (w j ∅) = 0
        rw [(hv j).1,(hw j).1,max_self]
      · exact fun A B h => max_le_max ((hv j).2 A B h) ((hw j).2 A B h)
    · intro j hj; funext B; simp [z,hsame j hj]
    · intro B; rw [← hpat]; simp only [z,lt_max_iff, ← (hp B).1,or_self]
  let J := fun (t : Profile n m) U => selectedIndex ord i D (discount ϵ U) t
  let μ := discountMeasure n m
  let p := fun B => μ.real {U | J z U = some B}
  let d := (deltaI v w i).toReal
  let e := 1-1/(m:ℝ)
  have hlog : ∀ B ∈ D, Real.log (z i B / v i B) + Real.log (z i B / w i B) ≤ d := by
    intro B hB
    have hvB := (hpat B).mpr hB
    have hwB := (hp B).1.mp hvB
    have h := (hp B).2 hvB
    unfold z d
    rcases le_total (v i B) (w i B) with h'|h'
    · rw [max_eq_right h',div_self hwB.ne',Real.log_one,add_zero,Real.log_div hwB.ne' hvB.ne']
      rw [Real.log_div hvB.ne' hwB.ne'] at h
      exact (by linarith [neg_le_abs (Real.log (v i B) - Real.log (w i B))])
    · rw [max_eq_left h',div_self hvB.ne',Real.log_one,zero_add]
      exact (le_abs_self _).trans h
  have hmass : (∑ B ∈ D, p B ^ e) ≤ (D.card : ℝ) ^ (1 / (m : ℝ)) :=
    concave_sum D p (fun _ => measureReal_nonneg) (idx_sum ord i z D ϵ) hm
  have hsub : {U | J v U ≠ J w U} ⊆ {U | J v U ≠ J z U} ∪ {U | J w U ≠ J z U} := by
    intro U hU
    by_cases he : J v U = J z U
    · exact Or.inr (fun h => hU (he.trans h.symm))
    · exact Or.inl he
  apply le_trans ((measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _))
  apply le_trans (add_le_add (claim_4_10 hm ord h0 h1 i v D v z hu hz (fun B => le_max_left _ _))
    (claim_4_10 hm ord h0 h1 i v D w z hw' hz (fun B => le_max_right _ _)))
  rw [← mul_add,← Finset.sum_add_distrib]
  have hs : ∑ B ∈ D, (Real.log (z i B / v i B) * (p B)^e + Real.log (z i B / w i B) * (p B)^e) ≤
      d * (D.card : ℝ) ^ (1 / (m : ℝ)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hmass ENNReal.toReal_nonneg)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro B hB
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hlog B hB) (Real.rpow_nonneg measureReal_nonneg _)
  apply le_trans (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (m:ℝ)/ϵ))
  unfold d D
  exact le_of_eq (by ring)

private theorem measurable_chance {n m : ℕ} (ord : LinearOrder (Alloc n m)) (ϵ : ℝ) (v : Profile n m) (i : Fin n) :
    Measurable (fun U => discount ϵ U i ((selected ord (discount ϵ U) v).1 i)) :=
  measurable_cases (measurable_selected ord ϵ v) (fun U T => discount ϵ U i (T.1 i))
    (fun T => measurable_discount ϵ i _)

private theorem measurable_delivery {n m : ℕ} (ord : LinearOrder (Alloc n m)) (ϵ : ℝ) (v : Profile n m) (i : Fin n) :
    MeasurableSet {ω : DiscountSeed n m | ω.2 i < discount ϵ ω.1 i ((selected ord (discount ϵ ω.1) v).1 i)} :=
  measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) ((measurable_chance ord ϵ v i).comp measurable_fst)

private theorem measurable_disc_alloc {n m : ℕ} (ord : LinearOrder (Alloc n m)) (ϵ : ℝ) :
    (randomDiscount ord ϵ).Measurable := by
  intro v _
  let g := fun (ω : DiscountSeed n m) i => if ω.2 i < discount ϵ ω.1 i ((selected ord (discount ϵ ω.1) v).1 i)
    then true else false
  have hg : Measurable g := by
    apply measurable_pi_lambda
    intro i
    exact Measurable.ite (measurable_delivery ord ϵ v i) measurable_const measurable_const
  let f := fun p : Alloc n m × (Fin n → Bool) => p.1.restrict (Finset.univ.filter fun i => p.2 i)
  have he : (randomDiscount ord ϵ).alloc v = fun ω => f (selected ord (discount ϵ ω.1) v, g ω) := by
    funext ω
    simp [randomDiscount,deliveredSet,g,f]
  rw [he]
  exact (measurable_of_finite f).comp (((measurable_selected ord ϵ v).comp measurable_fst).prodMk hg)

private theorem costs_nonneg {n m : ℕ} (p q : Alloc n m → ℝ) :
    BddBelow {c | ∃ γ, IsCoupling p q γ ∧ c = couplingCost γ} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨γ,hγ,rfl⟩
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hγ.1 x) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _)

private theorem costs_ne {n m : ℕ} {p q : Alloc n m → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    Set.Nonempty {c | ∃ γ, IsCoupling p q γ ∧ c = couplingCost γ} := by
  refine ⟨_, fun x => p x.1 * q x.2, ⟨fun x => mul_nonneg (hp.1 _) (hq.1 _), ?_, ?_⟩, rfl⟩
  · intro S; simp only [← Finset.mul_sum, hq.2, mul_one]
  · intro T; simp only [← Finset.sum_mul, hp.2, one_mul]

private theorem pushed_integral {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (g : Ω → A) (hg : Measurable g) (f : A → ℝ) :
    (∫ ω, f (g ω) ∂μ) = ∑ a, μ.real {ω | g ω = a} * f a := by
  rw [← integral_map hg.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_eq_mul,measureReal_def,Measure.map_apply hg (measurableSet_singleton _)]
  rfl

private theorem joint_cost {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ} (A B : Ω → Alloc n m) (ha : Measurable A) (hb : Measurable B) :
    emd (fun S => μ.real {ω | A ω = S}) (fun T => μ.real {ω | B ω = T}) ≤
      ∫ ω, l1Dist (A ω) (B ω) ∂μ := by
  let g := fun ω => (A ω,B ω)
  have hg : Measurable g := ha.prodMk hb
  let γ := fun x => μ.real {ω | g ω = x}
  have hc : IsCoupling (fun S => μ.real {ω | A ω = S}) (fun T => μ.real {ω | B ω = T}) γ := by
    refine ⟨fun _ => measureReal_nonneg,?_,?_⟩
    · intro S
      have h := pushed_integral (μ := μ) g hg (fun x => if x.1 = S then 1 else 0)
      rw [Fintype.sum_prod_type] at h
      have h' := integral_indicator_one (μ := μ) (ha (measurableSet_singleton S))
      simp only [← Finset.sum_mul] at h
      simp [mul_ite] at h
      exact (h'.symm.trans h).symm
    · intro T
      have h := pushed_integral (μ := μ) g hg (fun x => if x.2 = T then 1 else 0)
      rw [Fintype.sum_prod_type,Finset.sum_comm] at h
      have h' := integral_indicator_one (μ := μ) (hb (measurableSet_singleton T))
      simp only [← Finset.sum_mul] at h
      simp [mul_ite] at h
      exact (h'.symm.trans h).symm
  apply csInf_le (costs_nonneg _ _)
  exact ⟨γ,hc,pushed_integral g hg (fun x => l1Dist x.1 x.2)⟩

private theorem cost_cap {n m : ℕ} (S T : Alloc n m) {r : ℕ}
    (hs : (∑ i, (S.1 i).card) ≤ r) (ht : (∑ i, (T.1 i).card) ≤ r) : l1Dist S T ≤ 2 * r := by
  have h : ∀ A : Alloc n m, (∑ i, ∑ j, incidence A i j) = ((∑ i, (A.1 i).card : ℕ) : ℝ) := by
    intro A
    simp [incidence]
  have hle : l1Dist S T ≤ ∑ i, ∑ j, (incidence S i j + incidence T i j) := by
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    unfold incidence; split_ifs <;> norm_num
  simp only [Finset.sum_add_distrib,h] at hle
  linarith [Nat.cast_le (α := ℝ) |>.mpr hs, Nat.cast_le (α := ℝ) |>.mpr ht]

private theorem size_cap {n m : ℕ} (T : Alloc n m) : (∑ i, (T.1 i).card) ≤ m := by
  have h : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) T.1 := fun a _ b _ h => T.2 a b h
  rw [← Finset.card_biUnion h]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

private theorem claim_4_6 {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Alloc n m)) {ϵ : ℝ} (h0 : 0 < ϵ)
    (h1 : ϵ < 1) (v w : Profile n m) (hv : IsProfile v) (hw : IsProfile w) :
    emd ((randomDiscount ord ϵ).law (discountSeedMeasure n m) v)
        ((randomDiscount ord ϵ).law (discountSeedMeasure n m) w) ≤
      2 * (m : ℝ) * (discountMeasure n m).real
        {U | selected ord (discount ϵ U) v ≠ selected ord (discount ϵ U) w} := by
  let A := (randomDiscount ord ϵ).alloc v
  let B := (randomDiscount ord ϵ).alloc w
  let μ := discountSeedMeasure n m
  have ha : Measurable A := measurable_disc_alloc ord ϵ _ hv
  have hb : Measurable B := measurable_disc_alloc ord ϵ _ hw
  let E := {U | selected ord (discount ϵ U) v ≠ selected ord (discount ϵ U) w}
  have hE : MeasurableSet E := by
    exact (measurableSet_eq_fun (measurable_selected ord ϵ v) (measurable_selected ord ϵ w)).compl
  have hf : MeasurePreserving Prod.fst μ (discountMeasure n m) := measurePreserving_fst
  have hi : Integrable (fun ω => l1Dist (A ω) (B ω)) μ :=
    (integrable_map_measure (measurable_of_finite (fun p : Alloc n m × Alloc n m => l1Dist p.1 p.2)).aestronglyMeasurable
      (ha.prodMk hb).aemeasurable).mp Integrable.of_finite
  apply le_trans (joint_cost (μ := μ) A B ha hb)
  calc
    _ ≤ ∫ ω, (Prod.fst ⁻¹' E).indicator (fun _ => (2:ℝ)*m) ω ∂μ := by
      apply integral_mono hi ((integrable_const _).indicator (hf.measurable hE))
      intro ω
      by_cases h : ω ∈ Prod.fst ⁻¹' E
      · rw [Set.indicator_of_mem h]
        exact cost_cap _ _ (size_cap _) (size_cap _)
      · have he : selected ord (discount ϵ ω.1) v = selected ord (discount ϵ ω.1) w := not_ne_iff.mp h
        have hAB : A ω = B ω := by simp only [A,B,randomDiscount,deliveredSet,he]
        simp [Set.indicator_of_notMem h,hAB,l1Dist]
    _ = _ := by
      rw [integral_indicator_const _ (hf.measurable hE),smul_eq_mul,mul_comm,measureReal_def,
        hf.measure_preimage hE.nullMeasurableSet]
      rfl

private theorem emd_triangle {n m : ℕ} {p q r : Alloc n m → ℝ} (hp : IsLaw p) (hq : IsLaw q) (hr : IsLaw r) :
    emd p r ≤ emd p q + emd q r := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (costs_ne hp hq)
  rintro _ ⟨γ,hγ,rfl⟩
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  apply le_csInf (costs_ne hq hr)
  rintro _ ⟨δ,hδ,rfl⟩
  rw [sub_le_iff_le_add]
  let g := fun S U T => γ (S,U) * δ (U,T) / q U
  have gn : ∀ S U T, 0 ≤ g S U T := fun S U T => div_nonneg (mul_nonneg (hγ.1 _) (hδ.1 _)) (hq.1 _)
  have grow : ∀ S U, ∑ T, g S U T = γ (S,U) := by
    intro S U
    simp only [g, ← Finset.sum_div, ← Finset.mul_sum, hδ.2.1]
    by_cases h : q U = 0
    · have hb := Finset.single_le_sum (f := fun S => γ (S,U)) (fun _ _ => hγ.1 _) (Finset.mem_univ S)
      rw [hγ.2.2,h] at hb
      simp [h,le_antisymm hb (hγ.1 _)]
    · exact mul_div_cancel_right₀ _ h
  have gcol : ∀ U T, ∑ S, g S U T = δ (U,T) := by
    intro U T
    simp only [g, ← Finset.sum_div, ← Finset.sum_mul, hγ.2.2]
    by_cases h : q U = 0
    · have hb := Finset.single_le_sum (f := fun T => δ (U,T)) (fun _ _ => hδ.1 _) (Finset.mem_univ T)
      rw [hδ.2.1,h] at hb
      simp [h,le_antisymm hb (hδ.1 _)]
    · rw [mul_comm, mul_div_cancel_right₀ _ h]
  let η := fun x : Alloc n m × Alloc n m => ∑ U, g x.1 U x.2
  have he : IsCoupling p r η := by
    refine ⟨fun _ => Finset.sum_nonneg (fun _ _ => gn _ _ _), ?_, ?_⟩
    · intro S
      change ∑ T, ∑ U, g S U T = _
      rw [Finset.sum_comm]
      simp only [grow, hγ.2.1]
    · intro T
      change ∑ S, ∑ U, g S U T = _
      rw [Finset.sum_comm]
      simp only [gcol, hδ.2.2]
  apply le_trans (csInf_le (costs_nonneg p r) ⟨η,he,rfl⟩)
  have ht : ∀ S U T : Alloc n m, l1Dist S T ≤ l1Dist S U + l1Dist U T := by
    intro S U T
    simp only [l1Dist, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => abs_sub_le _ _ _
  calc
    _ ≤ ∑ S, ∑ T, ∑ U, g S U T * (l1Dist U T + l1Dist S U) := by
      rw [couplingCost,Fintype.sum_prod_type]
      simp only [η, Finset.sum_mul]
      apply Finset.sum_le_sum; intro S _
      apply Finset.sum_le_sum; intro T _
      apply Finset.sum_le_sum; intro U _
      rw [add_comm]
      exact mul_le_mul_of_nonneg_left (ht _ _ _) (gn _ _ _)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, couplingCost, Fintype.sum_prod_type]
      congr 1
      · rw [Finset.sum_comm]
        conv_lhs => arg 2; ext T; rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, gcol]
        rw [Finset.sum_comm]
      · conv_lhs => arg 2; ext S; rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, grow]

private theorem emd_diag {n m : ℕ} {p : Alloc n m → ℝ} (hp : IsLaw p) : emd p p ≤ 0 := by
  let γ := fun x : Alloc n m × Alloc n m => if x.1 = x.2 then p x.1 else 0
  have hγ : IsCoupling p p γ := by
    refine ⟨fun x => ?_, ?_, ?_⟩
    · unfold γ; split; exact hp.1 _; exact le_rfl
    · intro S; simp [γ]
    · intro T; simp [γ]
  apply csInf_le (costs_nonneg p p)
  exact ⟨γ,hγ,by simp [couplingCost,Fintype.sum_prod_type,γ,ite_mul,l1Dist]⟩

private theorem lemma_2_8_part_3 {n m : ℕ} (P : Profile n m → Alloc n m → ℝ)
    (hP : ∀ v, IsProfile v → IsLaw (P v)) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ (i : Fin n) (v w : Profile n m), IsProfile v → IsProfile w → (∀ h, h ≠ i → v h = w h) →
      deltaI v w i ≠ ⊤ → emd (P v) (P w) ≤ K * (deltaI v w i).toReal) :
    IsLipschitz P K := by
  intro v w hv hw hfin
  have hδ : ∀ i, deltaI v w i ≠ ⊤ := fun i => ne_top_of_le_ne_top hfin
    (Finset.single_le_sum (f := deltaI v w) (fun _ _ => bot_le) (Finset.mem_univ i))
  let u := fun (A : Finset (Fin n)) (i : Fin n) => if i ∈ A then w i else v i
  have hu : ∀ A, IsProfile (u A) := by
    intro A i
    unfold u
    split
    · exact hw i
    · exact hv i
  have step : ∀ A, emd (P v) (P (u A)) ≤ K * ∑ i ∈ A, (deltaI v w i).toReal := by
    intro A
    induction A using Finset.induction_on with
    | empty => simpa [u] using emd_diag (hP _ hv)
    | @insert i A hi ih =>
      have he : deltaI (u A) (u (insert i A)) i = deltaI v w i := by simp [deltaI,u,hi]
      have hd := h i _ _ (hu A) (hu (insert i A)) (fun j hj => by simp [u,hj]) (by rw [he]; exact hδ i)
      rw [he] at hd
      rw [Finset.sum_insert hi, add_comm, mul_add]
      exact (emd_triangle (hP _ hv) (hP _ (hu A)) (hP _ (hu (insert i A)))).trans (add_le_add ih hd)
  rw [profileDist, ENNReal.toReal_sum (fun i _ => hδ i)]
  simpa [u] using step Finset.univ

private theorem law_integral {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : Mechanism n m Ω) {v : Profile n m} (hv : Measurable (M.alloc v))
    (f : Alloc n m → ℝ) : (∫ ω, f (M.alloc v ω) ∂μ) = ∑ T, M.law μ v T * f T := by
  rw [← integral_map hv.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro T _
  rw [smul_eq_mul, measureReal_def, Measure.map_apply hv (measurableSet_singleton _)]
  rfl

private theorem law_int {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Ω → Alloc n m} (hA : Measurable A) (f : Alloc n m → ℝ) :
    Integrable (fun ω => f (A ω)) μ :=
  (integrable_map_measure (measurable_of_finite f).aestronglyMeasurable hA.aemeasurable).mp Integrable.of_finite

private theorem law_valid {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : Mechanism n m Ω) {v : Profile n m} (hv : Measurable (M.alloc v)) :
    IsLaw (M.law μ v) := by
  refine ⟨fun _ => measureReal_nonneg, ?_⟩
  simpa using (law_integral μ M hv (fun _ => 1)).symm

private theorem selected_equal {n m : ℕ} (ord : LinearOrder (Alloc n m)) (a : Fin n → Finset (Fin m) → ℝ)
    (i : Fin n) (v w : Profile n m) (hv : IsProfile v) (hw : IsProfile w)
    (he : ∀ j, j ≠ i → v j = w j) (hδ : deltaI v w i ≠ ⊤)
    (h : selectedIndex ord i (positiveBundles (v i)) a v = selectedIndex ord i (positiveBundles (v i)) a w) :
    selected ord a v = selected ord a w := by
  let S := selected ord a v
  let T := selected ord a w
  have hz : ∀ B, B ∉ positiveBundles (v i) → v i B = 0 ∧ w i B = 0 := by
    intro B hB
    have hn : ¬0 < v i B := fun h' => hB (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩)
    exact ⟨le_antisymm (not_lt.mp hn) (nonneg_val (hv i) _),
      le_antisymm (not_lt.mp (fun h' => hn ((pattern_of_finite i v w hv hw hδ B).1.mpr h'))) (nonneg_val (hw i) _)⟩
  have hval : a i (S.1 i)*v i (S.1 i) - a i (S.1 i)*w i (S.1 i) =
      a i (T.1 i)*v i (T.1 i) - a i (T.1 i)*w i (T.1 i) := by
    change allocIndex i _ S = allocIndex i _ T at h
    unfold allocIndex at h
    by_cases hS : S.1 i ∈ positiveBundles (v i) <;> by_cases hT : T.1 i ∈ positiveBundles (v i) <;>
      simp only [hS,hT,if_true,if_false] at h
    · rw [Option.some.inj h]
    · contradiction
    · contradiction
    · simp [(hz _ hS).1,(hz _ hS).2,(hz _ hT).1,(hz _ hT).2]
  have hd : discountedWelfare a v S - discountedWelfare a w S = discountedWelfare a v T - discountedWelfare a w T := by
    rw [disc_split _ v S i,disc_split _ w S i,disc_split _ v T i,disc_split _ w T i,disc_rest _ i he]
    linarith
  have hv' : discountedWelfare a v T ≤ discountedWelfare a v S := (sel_opt ord a v).1 _
  have hw' : discountedWelfare a w S ≤ discountedWelfare a w T := (sel_opt ord a w).1 _
  letI := ord
  apply le_antisymm
  · apply (sel_opt ord a v).2
    intro X
    exact ((sel_opt ord a v).1 X).trans (show discountedWelfare a v S ≤ discountedWelfare a v T by linarith)
  · apply (sel_opt ord a w).2
    intro X
    exact ((sel_opt ord a w).1 X).trans (show discountedWelfare a w T ≤ discountedWelfare a w S by linarith)

private theorem lemma_4_5 {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Alloc n m)) {ϵ : ℝ} (h0 : 0 < ϵ)
    (h1 : ϵ < 1) :
    (randomDiscount ord ϵ).Measurable ∧
    IsLipschitz ((randomDiscount ord ϵ).law (discountSeedMeasure n m))
      (2 * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m - 1) ^ (1 / (m : ℝ)) / ϵ) ∧
    2 * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m - 1) ^ (1 / (m : ℝ)) / ϵ < 4 * (m : ℝ) ^ 2 / ϵ := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have h1m : 0 < 1 / (m : ℝ) := by positivity
  have hp : 0 ≤ (2 : ℝ)^m-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  refine ⟨measurable_disc_alloc _ _, ?_, ?_⟩
  · have law : ∀ v, IsProfile v → IsLaw ((randomDiscount ord ϵ).law (discountSeedMeasure n m) v) :=
      fun v hv => law_valid _ _ (measurable_disc_alloc ord ϵ v hv)
    apply lemma_2_8_part_3 _ law _ (by positivity)
    intro i v w hv hw he hδ
    let D := positiveBundles (v i)
    have hs : D ⊆ (Finset.univ.erase (∅ : Finset (Fin m))) := by
      intro B hB
      refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
      intro heq
      have h := (Finset.mem_filter.mp hB).2
      rw [heq,(hv i).1] at h
      exact lt_irrefl _ h
    have hcard : (D.card : ℝ) ≤ (2 : ℝ)^m - 1 := by
      have hb := Finset.card_le_card hs
      rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_finset,Fintype.card_fin] at hb
      have hc : D.card + 1 ≤ 2^m := by have := one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n := m); omega
      rw [le_sub_iff_add_le]
      exact_mod_cast hc
    have hcap := Real.rpow_le_rpow (Nat.cast_nonneg _) hcard h1m.le
    apply (claim_4_6 hm ord h0 h1 v w hv hw).trans
    have hs' : {U | selected ord (discount ϵ U) v ≠ selected ord (discount ϵ U) w} ⊆
        {U | selectedIndex ord i D (discount ϵ U) v ≠ selectedIndex ord i D (discount ϵ U) w} := by
      intro U hn h
      exact hn (selected_equal ord _ i v w hv hw he hδ h)
    apply le_trans (mul_le_mul_of_nonneg_left ((measureReal_mono hs').trans
      (lemma_4_8 hm ord h0 h1 i v w hv hw he hδ)) (by positivity))
    calc
      _ = 2 * (m : ℝ)^2 * (D.card : ℝ)^(1/(m:ℝ)) / ϵ * (deltaI v w i).toReal := by unfold D; ring
      _ ≤ _ := by gcongr
  · have hroot : ((2 : ℝ)^m-1) ^ (1/(m:ℝ)) < 2 := by
      have he : ((2 : ℝ)^m)^(1/(m:ℝ)) = (2 : ℝ) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),mul_one_div_cancel hm'.ne',Real.rpow_one]
      exact (Real.rpow_lt_rpow hp (by linarith : (2:ℝ)^m-1 < (2:ℝ)^m) h1m).trans_eq he
    apply (div_lt_div_iff_of_pos_right h0).mpr
    nlinarith [mul_lt_mul_of_pos_left hroot (show 0 < (m : ℝ)^2 by positivity)]

private theorem pay_bound {n m : ℕ} (ord : LinearOrder (Alloc n m)) (a : Fin n → Finset (Fin m) → ℝ)
    (ha : ∀ j B, 0 ≤ a j B) (v : Profile n m) (hv : IsProfile v) (i : Fin n) :
    0 ≤ expectedPayment ord a v i ∧ expectedPayment ord a v i ≤ a i ((selected ord a v).1 i) * v i ((selected ord a v).1 i) := by
  unfold expectedPayment
  refine ⟨sub_nonneg.mpr (Finset.le_sup' (othersDiscounted a v i) (Finset.mem_univ _)),?_⟩
  rw [sub_le_iff_le_add', ← disc_split]
  apply Finset.sup'_le
  intro T _
  apply le_trans _ ((sel_opt ord a v).1 T)
  rw [disc_split a v T i]
  have hn := (hv i).2 ∅ (T.1 i) (Finset.empty_subset _)
  rw [(hv i).1] at hn
  exact le_add_of_nonneg_right (mul_nonneg (ha i _) hn)

private theorem measurable_disc_pay {n m : ℕ} (ord : LinearOrder (Alloc n m)) (ϵ : ℝ) :
    (randomDiscount ord ϵ).PayMeasurable := by
  intro v _ i
  let g := fun U => othersDiscounted (discount ϵ U) v i
  have hg : ∀ T, Measurable (fun U => g U T) := by
    intro T
    apply Finset.measurable_sum
    exact fun j _ => (measurable_discount ϵ j _).mul measurable_const
  have hsup : Measurable (fun U => Finset.univ.sup' Finset.univ_nonempty (g U)) := by
    have h := Finset.measurable_sup' Finset.univ_nonempty (f := fun T U => g U T) (fun T _ => hg T)
    convert h using 1
    funext U
    simp only [Finset.sup'_apply]
  have hh : Measurable (fun U => expectedPayment ord (discount ϵ U) v i) :=
    hsup.sub (measurable_cases (measurable_selected ord ϵ v) g hg)
  exact Measurable.ite (measurable_delivery ord ϵ v i)
    ((hh.div (measurable_chance ord ϵ v i)).comp measurable_fst) measurable_const

private theorem coin_value {n : ℕ} (i : Fin n) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    (∫ C, if C i < a then x else 0 ∂(Measure.pi fun _ : Fin n => unitLaw)) = a * x := by
  let μ := Measure.pi fun _ : Fin n => unitLaw
  have hp : MeasurePreserving (fun C => C i) μ unitLaw := measurePreserving_eval _ _
  have he : μ.real {C | C i < a} = a := by
    apply Eq.trans _ (uniform_lt ha)
    rw [measureReal_def,measureReal_def,← hp.map_eq,Measure.map_apply hp.measurable measurableSet_Iio]
    rfl
  have h := integral_indicator_const (μ := μ) x (measurableSet_lt (measurable_pi_apply i) (measurable_const (a := a)))
  rw [he,smul_eq_mul] at h
  exact h

private theorem lemma_4_4 {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Alloc n m)) {ϵ : ℝ} (h0 : 0 < ϵ)
    (h1 : ϵ < 1) :
    (randomDiscount ord ϵ).IsExPostIR (discountSeedMeasure n m) ∧
      ∀ v : Profile n m, IsProfile v → ∀ i, ∀ᵐ ω ∂(discountSeedMeasure n m),
        0 ≤ (randomDiscount ord ϵ).pay v ω i := by
  have hs : ∀ᵐ ω ∂discountSeedMeasure n m, ∀ j B, ω.1 j B ∈ Set.Icc (0 : ℝ) 1 := by
    exact (Measure.quasiMeasurePreserving_fst (μ := discountMeasure n m) (ν := Measure.pi (fun _ : Fin n => unitLaw))).ae
      (disc_support n m)
  have hb : ∀ v : Profile n m, IsProfile v → ∀ i, ∀ᵐ ω ∂discountSeedMeasure n m,
      0 ≤ (randomDiscount ord ϵ).pay v ω i ∧ (randomDiscount ord ϵ).pay v ω i ≤
        v i (((randomDiscount ord ϵ).alloc v ω).1 i) := by
    intro v hv i
    filter_upwards [hs] with ω hω
    have hp : ∀ j B, 0 < discount ϵ ω.1 j B := fun j B =>
      lt_of_lt_of_le (sub_pos.mpr h1) (disc_bound h0 ω.1 hω j B).1
    have ht := pay_bound ord (discount ϵ ω.1) (fun j B => (hp j B).le) v hv i
    simp only [randomDiscount,Alloc.restrict,deliveredSet,Finset.mem_filter,Finset.mem_univ,true_and]
    split
    · refine ⟨div_nonneg ht.1 (hp i _).le,(div_le_iff₀ (hp i _)).mpr ?_⟩
      rw [mul_comm]; exact ht.2
    · rw [(hv i).1]; exact ⟨le_rfl,le_rfl⟩
  refine ⟨fun v hv i => ?_,fun v hv i => ?_⟩
  · filter_upwards [hb v hv i] with ω hω using sub_nonneg.mpr hω.2
  · filter_upwards [hb v hv i] with ω hω using hω.1

private theorem valid_update {n m : ℕ} {v : Profile n m} (hv : IsProfile v) (i : Fin n)
    {u : Finset (Fin m) → ℝ} (hu : IsValuation u) : IsProfile (Function.update v i u) := by
  intro j
  by_cases h : j = i
  · simpa [h] using hu
  · simpa [h] using hv j

private theorem seed_ir {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Alloc n m)) {ϵ : ℝ}
    (h0 : 0 < ϵ) (h1 : ϵ < 1) (v : Profile n m) (hv : IsProfile v) (i : Fin n) :
    Integrable (fun ω => (randomDiscount ord ϵ).pay v ω i) (discountSeedMeasure n m) := by
  obtain ⟨h,hp⟩ := lemma_4_4 hm ord h0 h1
  apply (integrable_const (v i Finset.univ)).mono' ((measurable_disc_pay ord ϵ _ hv i).aestronglyMeasurable)
  filter_upwards [h v hv i,hp v hv i] with ω hω hω'
  rw [Real.norm_eq_abs,abs_of_nonneg hω']
  exact (sub_nonneg.mp hω).trans ((hv i).2 _ _ (Finset.subset_univ _))

private theorem conditional_utility {n m : ℕ} (ord : LinearOrder (Alloc n m)) {ϵ : ℝ}
    (h0 : 0 < ϵ) (h1 : ϵ < 1) (i : Fin n) (v w : Profile n m) (hv : IsProfile v)
    (he : ∀ j, j ≠ i → w j = v j) (U : Fin n → Finset (Fin m) → ℝ)
    (hU : ∀ j B, U j B ∈ Set.Icc (0 : ℝ) 1) :
    (∫ C, v i (((randomDiscount ord ϵ).alloc w (U,C)).1 i) - (randomDiscount ord ϵ).pay w (U,C) i
      ∂(Measure.pi fun _ : Fin n => unitLaw)) =
      discountedWelfare (discount ϵ U) v (selected ord (discount ϵ U) w) -
      Finset.univ.sup' Finset.univ_nonempty (othersDiscounted (discount ϵ U) v i) := by
  let a := discount ϵ U
  let T := selected ord a w
  let x := a i (T.1 i)
  have ht := disc_bound h0 U hU i (T.1 i)
  have hx : 0 < x := lt_of_lt_of_le (sub_pos.mpr h1) ht.1
  have eq : ∀ C : Fin n → ℝ, v i (((randomDiscount ord ϵ).alloc w (U,C)).1 i) -
      (randomDiscount ord ϵ).pay w (U,C) i = if C i < x then v i (T.1 i) - expectedPayment ord a w i / x else 0 := by
    intro C
    simp only [randomDiscount,Alloc.restrict,deliveredSet,Finset.mem_filter,Finset.mem_univ,true_and]
    change v i (if C i < x then T.1 i else ∅) - (if C i < x then expectedPayment ord a w i / x else 0) = _
    split
    · rfl
    · rw [(hv i).1,sub_zero]
  simp_rw [eq]
  rw [coin_value i (show x ∈ Set.Icc (0 : ℝ) 1 from ⟨hx.le,ht.2⟩),mul_sub,mul_div_cancel₀ _ hx.ne',
    expectedPayment, disc_rest a i he, disc_split _ _ _ i]
  change x * v i (T.1 i) - (_ - othersDiscounted a v i T) = othersDiscounted a v i T + x * v i (T.1 i) - _
  ring

private theorem lemma_4_3 {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Alloc n m)) {ϵ : ℝ} (h0 : 0 < ϵ)
    (h1 : ϵ < 1) : (randomDiscount ord ϵ).IsTIE (discountSeedMeasure n m) := by
  refine ⟨fun v hv i => seed_ir hm ord h0 h1 v hv i, ?_⟩
  intro i v u hv hu
  let w := Function.update v i u
  have hw : IsProfile w := valid_update hv i hu
  let f := fun t (ω : DiscountSeed n m) => v i (((randomDiscount ord ϵ).alloc t ω).1 i) -
    (randomDiscount ord ϵ).pay t ω i
  have hi : ∀ t, IsProfile t → Integrable (f t) (discountSeedMeasure n m) := fun t ht =>
    (law_int _ (measurable_disc_alloc ord ϵ t ht) (fun S => v i (S.1 i))).sub (seed_ir hm ord h0 h1 t ht i)
  change (∫ ω, f w ω ∂discountSeedMeasure n m) ≤ ∫ ω, f v ω ∂discountSeedMeasure n m
  unfold discountSeedMeasure at hi ⊢
  rw [integral_prod _ (hi w hw),integral_prod _ (hi v hv)]
  apply integral_mono_ae (hi w hw).integral_prod_left (hi v hv).integral_prod_left
  filter_upwards [disc_support n m] with U hU
  unfold f
  rw [conditional_utility ord h0 h1 i v w hv (by intro j hj; simp [w,hj]) U hU,
    conditional_utility ord h0 h1 i v v hv (fun _ _ => rfl) U hU]
  exact sub_le_sub ((sel_opt ord _ v).1 _) le_rfl

private theorem conditional_welfare {n m : ℕ} (ord : LinearOrder (Alloc n m)) {ϵ : ℝ}
    (h0 : 0 < ϵ) (h1 : ϵ < 1) (v : Profile n m) (hv : IsProfile v) (U : Fin n → Finset (Fin m) → ℝ)
    (hU : ∀ j B, U j B ∈ Set.Icc (0 : ℝ) 1) :
    (1 - ϵ) * opt v ≤ ∫ C, welfare v (((randomDiscount ord ϵ).alloc v (U,C)).1)
      ∂(Measure.pi fun _ : Fin n => unitLaw) := by
  let a := discount ϵ U
  let T := selected ord a v
  let μ := Measure.pi fun _ : Fin n => unitLaw
  let f := fun i (C : Fin n → ℝ) => if C i < a i (T.1 i) then v i (T.1 i) else 0
  have hf : ∀ i, Integrable (f i) μ := by
    intro i
    have h : MeasurableSet {C : Fin n → ℝ | C i < a i (T.1 i)} :=
      measurableSet_lt (measurable_pi_apply i) measurable_const
    exact (integrable_const _).indicator h
  have he : ∀ C, welfare v (((randomDiscount ord ϵ).alloc v (U,C)).1) = ∑ i, f i C := by
    intro C
    apply Finset.sum_congr rfl
    intro i _
    simp only [randomDiscount,Alloc.restrict,deliveredSet,Finset.mem_filter,Finset.mem_univ,true_and,
      apply_ite (v i),show v i ∅ = 0 from (hv i).1]
    rfl
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hf i)]
  have hc : ∀ i, ∫ C, f i C ∂μ = a i (T.1 i)*v i (T.1 i) := by
    intro i
    have h := disc_bound h0 U hU i (T.1 i)
    exact coin_value i ⟨(sub_pos.mpr h1).le.trans h.1,h.2⟩ _
  simp_rw [hc]
  obtain ⟨S,_,hs⟩ := Finset.exists_max_image Finset.univ (fun S : Alloc n m => welfare v S.1) Finset.univ_nonempty
  have ho : opt v ≤ welfare v S.1 := by apply Finset.sup'_le; exact hs
  apply le_trans (mul_le_mul_of_nonneg_left ho (sub_pos.mpr h1).le)
  apply le_trans _ ((sel_opt ord a v).1 S)
  rw [welfare,Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  exact mul_le_mul_of_nonneg_right (disc_bound h0 U hU i _).1 (nonneg_val (hv i) _)

theorem solution (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (ϵ : ℝ) (h0 : 0 < ϵ) (h1 : ϵ < 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (M : Mechanism n m Ω),
      M.Measurable ∧ M.PayMeasurable ∧ M.IsTIE μ ∧ M.IsExPostIR μ ∧
        IsApprox (M.law μ) (1 - ϵ) ∧ IsLipschitz (M.law μ) (4 * (m : ℝ) ^ 2 / ϵ) := by
  let ord : LinearOrder (Alloc n m) := LinearOrder.lift'
    (Fintype.equivFin (Alloc n m)) (Fintype.equivFin (Alloc n m)).injective
  let M := randomDiscount ord ϵ
  let μ := discountSeedMeasure n m
  obtain ⟨hM,hL,hc⟩ := lemma_4_5 hm ord h0 h1
  refine ⟨DiscountSeed n m,inferInstance,μ,inferInstance,M,hM,measurable_disc_pay ord ϵ,
    lemma_4_3 hm ord h0 h1,(lemma_4_4 hm ord h0 h1).1,?_,?_⟩
  · intro v hv
    let f := fun ω => welfare v (M.alloc v ω).1
    have hi : Integrable f μ := law_int μ (hM v hv) (fun T => welfare v T.1)
    unfold expectedWelfare
    rw [← law_integral μ M (hM v hv) (fun T => welfare v T.1)]
    change (1-ϵ)*opt v ≤ ∫ ω, f ω ∂μ
    unfold μ discountSeedMeasure at hi ⊢
    rw [integral_prod _ hi]
    apply le_trans (le_of_eq (show (1-ϵ)*opt v = ∫ _U, (1-ϵ)*opt v ∂discountMeasure n m by simp))
    apply integral_mono_ae (integrable_const _) hi.integral_prod_left
    filter_upwards [disc_support n m] with U hU
    exact conditional_welfare ord h0 h1 v hv U hU
  · intro v w hv hw hfin
    exact (hL v w hv hw hfin).trans (mul_le_mul_of_nonneg_right hc.le ENNReal.toReal_nonneg)
