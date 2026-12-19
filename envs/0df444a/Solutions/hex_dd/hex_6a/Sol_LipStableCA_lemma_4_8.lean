-- Prove2me | solution 1 for LipStableCA.lemma_4_8
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:33:01.996935+00:00
-- url     : https://prove2.me/submissions/0e672aaa-8e91-4965-9580-cb3fa7a3162c

import Definitions.hex_64.hex_42.Def_LipStableCA_discountIndex
import Definitions.hex_10.hex_9b.Def_LipStableCA_profileDist

open LipStableCA

open MeasureTheory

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

theorem solution {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Alloc n m)) {ϵ : ℝ} (h0 : 0 < ϵ)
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
