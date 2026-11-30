-- Prove2me | solution 1 for Peng1990.SMP.variational_data
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:33:04.187495+00:00
-- url     : https://prove2.me/submissions/f73f9128-0cee-4e90-8048-ab9081339802

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc
import Theorems.hex_5b.hex_2a.Thm_Peng1990_SMP_ito_add_B
import Theorems.hex_78.hex_fd.Thm_Peng1990_SMP_ito_moment
import Theorems.hex_50.hex_0b.Thm_Peng1990_SMP_ito_moment_memLp
import Theorems.hex_33.hex_22.Thm_Peng1990_SMP_ito_smul
import Theorems.hex_07.hex_28.Thm_Peng1990_SMP_perturb_admissible
import Theorems.hex_ba.hex_75.Thm_Peng1990_SMP_sde_exists
import Theorems.hex_4b.hex_f2.Thm_Peng1990_SMP_state_allMom

section
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix

namespace Peng1990.SMP.Var

theorem int_of_int_pow {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf0 : ∀ᵐ a ∂μ, 0 ≤ f a) (hfm : AEStronglyMeasurable f μ)
    {p : ℕ} (hp : 1 ≤ p) (hfp : Integrable (fun a => f a ^ p) μ) : Integrable f μ := by
  refine Integrable.mono' ((integrable_const 1).add hfp) hfm ?_
  filter_upwards [hf0] with a ha
  rw [Real.norm_of_nonneg ha]
  rcases le_or_gt (f a) 1 with h | h
  · have : 0 ≤ f a ^ p := pow_nonneg ha p
    simp only [Pi.add_apply]; linarith
  · have : f a ≤ f a ^ p := by
      calc f a = f a ^ 1 := (pow_one _).symm
        _ ≤ f a ^ p := pow_le_pow_right₀ h.le hp
    simp only [Pi.add_apply]; linarith

theorem jensen_pow {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf0 : ∀ᵐ a ∂μ, 0 ≤ f a) (hfm : AEStronglyMeasurable f μ)
    {p : ℕ} (hp : 1 ≤ p) (hfp : Integrable (fun a => f a ^ p) μ) :
    (∫ a, f a ∂μ) ^ p ≤ (μ.real Set.univ) ^ (p - 1) * ∫ a, f a ^ p ∂μ := by
  have hfi : Integrable f μ := int_of_int_pow hf0 hfm hp hfp
  rcases eq_zero_or_neZero μ with hμ | hμ
  · subst hμ
    simp only [integral_zero_measure]
    rw [zero_pow (by omega)]; simp
  have hm : 0 < μ.real Set.univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top _ _)
  set m := μ.real Set.univ with hm_def
  have hconv := (convexOn_pow p).map_average_le (continuous_pow p).continuousOn isClosed_Ici
    (by filter_upwards [hf0] with a ha using ha) hfi hfp
  simp only [average_eq, smul_eq_mul] at hconv
  rw [← hm_def] at hconv
  rw [mul_pow] at hconv
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hmq : 0 < m ^ (q + 1) := pow_pos hm _
  have := mul_le_mul_of_nonneg_left hconv hmq.le
  have e : m ^ (q + 1) * m⁻¹ = m ^ q := by
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ hm.ne', mul_one]
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hm.ne', one_pow, one_mul, ← mul_assoc, e] at this
  exact this

theorem pow_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℕ) :
    (a + b) ^ (p + 1) ≤ 2 ^ p * (a ^ (p + 1) + b ^ (p + 1)) := by
  have := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin 2)))
    (f := ![a, b]) (by intro i _; fin_cases i <;> simp [ha, hb]) p
  simpa [Fin.sum_univ_two] using this

theorem pow_add3_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (p : ℕ) :
    (a + b + c) ^ (p + 1) ≤ 3 ^ p * (a ^ (p + 1) + b ^ (p + 1) + c ^ (p + 1)) := by
  have := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin 3)))
    (f := ![a, b, c]) (by intro i _; fin_cases i <;> simp [ha, hb, hc]) p
  simpa [Fin.sum_univ_three] using this

theorem gronwall_Icc {g : ℝ → ℝ} {A B T M : ℝ} (hB : 0 ≤ B)
    (hg0 : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t) (hgM : ∀ t ∈ Set.Icc 0 T, g t ≤ M)
    (hgi : IntegrableOn g (Set.Icc 0 T))
    (h : ∀ t ∈ Set.Icc 0 T, g t ≤ A + B * ∫ s in Set.Icc 0 t, g s) :
    ∀ t ∈ Set.Icc 0 T, g t ≤ A * Real.exp (B * t) := by

  let Pn : ℕ → ℝ → ℝ := fun N s =>
    A * ∑ i ∈ Finset.range N, (B * s) ^ i / (i.factorial : ℝ) + M * (B * s) ^ N / (N.factorial : ℝ)
  have hint : ∀ N, ∀ t, 0 ≤ t → A + B * ∫ s in Set.Icc 0 t, Pn N s = Pn (N + 1) t := by
    intro N t ht
    have hpoly : ∀ i : ℕ, ∫ s in Set.Icc 0 t, (B * s) ^ i / (i.factorial : ℝ) =
        B ^ i * t ^ (i + 1) / ((i + 1).factorial : ℝ) := by
      intro i
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
      simp_rw [mul_pow, mul_div_assoc]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, integral_pow]
      simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
        zero_pow, sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    have hcont : ∀ i : ℕ, Integrable (fun s => (B * s) ^ i / (i.factorial : ℝ))
        (volume.restrict (Set.Icc 0 t)) := fun i =>
      (Continuous.integrableOn_Icc (by fun_prop))
    simp only [Pn]
    have iA : Integrable (fun s => A * ∑ i ∈ Finset.range N, (B * s) ^ i / (i.factorial : ℝ))
        (volume.restrict (Set.Icc 0 t)) := (integrable_finsetSum _ fun i _ => hcont i).const_mul A
    have iM : Integrable (fun s => M * (B * s) ^ N / (N.factorial : ℝ))
        (volume.restrict (Set.Icc 0 t)) :=
      ((hcont N).const_mul M).congr (Eventually.of_forall fun s => by simp only; ring)
    have hM : ∫ s in Set.Icc 0 t, M * (B * s) ^ N / (N.factorial : ℝ) =
        M * (B ^ N * t ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
      rw [← hpoly N, ← integral_const_mul]; congr 1; funext s; ring
    rw [integral_add iA iM, integral_const_mul, integral_finsetSum _ fun i _ => hcont i, hM]
    simp only [hpoly]
    rw [Finset.sum_range_succ' _ N]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    have hsum : B * (A * ∑ i ∈ Finset.range N, B ^ i * t ^ (i + 1) / ((i + 1).factorial : ℝ)) =
        A * ∑ i ∈ Finset.range N, (B * t) ^ (i + 1) / ((i + 1).factorial : ℝ) := by
      rw [← mul_assoc, mul_comm B A, mul_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    linear_combination hsum
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hA : 0 ≤ A := by
    have h0 := h 0 ⟨le_rfl, hT⟩
    have : ∫ s in Set.Icc (0:ℝ) 0, g s = 0 := by
      rw [Set.Icc_self]; exact setIntegral_measure_zero _ (by simp)
    rw [this, mul_zero, add_zero] at h0
    exact (hg0 0 ⟨le_rfl, hT⟩).trans h0
  have claim : ∀ N, ∀ t ∈ Set.Icc 0 T, g t ≤ Pn N t := by
    intro N
    induction N with
    | zero => intro t ht; simpa [Pn] using hgM t ht
    | succ N ih =>
      intro t ht
      rw [← hint N t ht.1]
      refine (h t ht).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hB))
      refine setIntegral_mono_on (hgi.mono_set (Set.Icc_subset_Icc_right ht.2)) ?_
        measurableSet_Icc (fun s hs => ih s ⟨hs.1, hs.2.trans ht.2⟩)
      exact Continuous.integrableOn_Icc (by fun_prop)
  have hx : 0 ≤ B * t := mul_nonneg hB ht.1
  have hbd : ∀ N, g t ≤ A * Real.exp (B * t) + M * ((B * t) ^ N / (N.factorial : ℝ)) := by
    intro N
    refine (claim N t ht).trans ?_
    simp only [Pn]
    rw [mul_div_assoc]
    gcongr
    exact Real.sum_le_exp_of_nonneg hx N
  have hlim : Tendsto (fun N : ℕ => A * Real.exp (B * t) + M * ((B * t) ^ N / (N.factorial : ℝ)))
      atTop (𝓝 (A * Real.exp (B * t) + M * 0)) :=
    tendsto_const_nhds.add ((FloorSemiring.tendsto_pow_div_factorial_atTop (B * t)).const_mul M)
  rw [mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim hbd

section Meas

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem prog_sm {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {x : ℝ≥0 → Ω → E} (hx : IsStronglyProgressive 𝓕 x) (T : ℝ≥0) :
    StronglyMeasurable (fun q : ℝ × Ω => x (min q.1.toNNReal T) q.2) := by
  have h := hx T
  let φ : ℝ × Ω → Set.Iic T × Ω := fun q => (⟨min q.1.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩, q.2)
  have hφ : @Measurable _ _ _ (Subtype.instMeasurableSpace.prod (𝓕 T)) φ := by
    refine @Measurable.prodMk _ _ _ _ Subtype.instMeasurableSpace (𝓕 T) _ _ ?_ ?_
    · exact (measurable_fst.real_toNNReal.min measurable_const).subtype_mk
    · exact measurable_snd.mono le_rfl (𝓕.le T)
  exact h.comp_measurable hφ

theorem restrict_prod_eq (P : Measure Ω) [SFinite P] (t : ℝ) :
    (volume.restrict (Set.Icc (0 : ℝ) t)).prod P =
      (volume.prod P).restrict (Set.Icc 0 t ×ˢ Set.univ) := by
  rw [← Measure.prod_restrict, Measure.restrict_univ]

theorem ae_mem_Icc (P : Measure Ω) [SFinite P] (t : ℝ) :
    ∀ᵐ q ∂((volume.restrict (Set.Icc (0 : ℝ) t)).prod P), q.1 ∈ Set.Icc 0 t := by
  rw [restrict_prod_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with q hq
  exact hq.1

theorem toNNReal_le_of_mem {s : ℝ} {t T : ℝ≥0} (hs : s ∈ Set.Icc (0 : ℝ) t) (htT : t ≤ T) :
    s.toNNReal ≤ T := by
  rw [Real.toNNReal_le_iff_le_coe]; exact hs.2.trans (by exact_mod_cast htT)

theorem prog_aesm {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {x : ℝ≥0 → Ω → E} (hx : IsStronglyProgressive 𝓕 x) {t T : ℝ≥0} (htT : t ≤ T)
    (P : Measure Ω) [SFinite P] :
    AEStronglyMeasurable (fun q : ℝ × Ω => x q.1.toNNReal q.2)
      ((volume.restrict (Set.Icc (0 : ℝ) t)).prod P) := by
  refine (prog_sm hx T).aestronglyMeasurable.congr ?_
  filter_upwards [ae_mem_Icc P t] with q hq
  simp only [min_eq_left (toNNReal_le_of_mem hq htT)]

theorem integrable_of_unif {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {F : ℝ≥0 → Ω → ℝ} (hF : IsStronglyProgressive 𝓕 F) {t T : ℝ≥0} (htT : t ≤ T)
    {S : ℝ} (hS : ∀ s ≤ T, Integrable (F s) P ∧ ∫ ω, ‖F s ω‖ ∂P ≤ S) :
    Integrable (fun q : ℝ × Ω => F q.1.toNNReal q.2)
      ((volume.restrict (Set.Icc (0 : ℝ) t)).prod P) := by
  have hm := prog_aesm hF htT P
  rw [integrable_prod_iff hm]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (hS _ (toNNReal_le_of_mem hs htT)).1
  · refine Integrable.mono' (integrable_const S) hm.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hS _ (toNNReal_le_of_mem hs htT)).2

theorem momBdd_bound {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {x : ℝ≥0 → Ω → E} (hx : IsStronglyProgressive 𝓕 x) {T : ℝ≥0} {m : ℕ}
    (h : MomBdd P T m x) :
    ∃ S, 0 ≤ S ∧ ∀ s ≤ T, Integrable (fun ω => ‖x s ω‖ ^ m) P ∧ ∫ ω, ‖x s ω‖ ^ m ∂P ≤ S := by
  refine ⟨(⨆ t ≤ T, ∫⁻ ω, ‖x t ω‖ₑ ^ m ∂P).toReal, ENNReal.toReal_nonneg, fun s hs => ?_⟩
  have hsm : StronglyMeasurable (x s) := (hx.stronglyAdapted s).mono (𝓕.le s)
  have hle : ∫⁻ ω, ‖x s ω‖ₑ ^ m ∂P ≤ ⨆ t ≤ T, ∫⁻ ω, ‖x t ω‖ₑ ^ m ∂P :=
    le_iSup₂ (f := fun t _ => ∫⁻ ω, ‖x t ω‖ₑ ^ m ∂P) s hs
  have hfin : ∫⁻ ω, ‖x s ω‖ₑ ^ m ∂P < ⊤ := hle.trans_lt h
  have heq : ∀ ω, ‖(‖x s ω‖ ^ m)‖ₑ = ‖x s ω‖ₑ ^ m := fun ω => by
    rw [Real.enorm_eq_ofReal (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hint : Integrable (fun ω => ‖x s ω‖ ^ m) P :=
    ⟨(hsm.norm.pow m).aestronglyMeasurable, by
      rw [HasFiniteIntegral]; simp_rw [heq]; exact hfin⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => by positivity)
    hint.aestronglyMeasurable]
  refine ENNReal.toReal_mono h.ne ?_
  refine le_trans (le_of_eq ?_) hle
  refine lintegral_congr fun ω => ?_
  rw [← heq, Real.enorm_eq_ofReal (by positivity)]

end Meas

section Path

theorem norm_le_sum {ι : Type*} [Fintype ι] (v : ι → ℝ) : ‖v‖ ≤ ∑ i, |v i| := by
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun i => |v i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)

theorem sumsum_pow_le {ι κ : Type*} [Fintype ι] [Fintype κ] (F : ι → κ → ℝ)
    (hF : ∀ i j, 0 ≤ F i j) (m : ℕ) :
    (∑ i, ∑ j, F i j) ^ (m + 1) ≤
      ((Fintype.card ι * Fintype.card κ : ℕ) : ℝ) ^ m * ∑ i, ∑ j, F i j ^ (m + 1) := by
  rw [← Fintype.sum_prod_type' (f := F), ← Fintype.sum_prod_type' (f := fun i j => F i j ^ (m + 1))]
  have := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (ι × κ)))
    (f := fun q => F q.1 q.2) (fun q _ => hF _ _) m
  simpa [Finset.card_univ, Fintype.card_prod] using this

theorem jensen_set {S : Set ℝ} (hSm : MeasurableSet S) (hS : volume S < ⊤) {f : ℝ → ℝ}
    (hf0 : ∀ s ∈ S, 0 ≤ f s) (hfm : AEStronglyMeasurable f (volume.restrict S)) (m : ℕ)
    (hfp : IntegrableOn (fun s => f s ^ (m + 1)) S) :
    (∫ s in S, f s) ^ (m + 1) ≤ (volume.real S) ^ m * ∫ s in S, f s ^ (m + 1) := by
  haveI : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hS.ne
  have := jensen_pow (volume.restrict S) (f := f) ((ae_restrict_iff' hSm).2 (ae_of_all _ hf0))
    hfm (p := m + 1) (by omega) hfp
  simpa [measureReal_restrict_apply_univ] using this

theorem path_bound {ι : Type*} [Fintype ι] {d : ℕ} (m : ℕ) {L t ε : ℝ} (hL : 0 ≤ L)
    (ht : 0 ≤ t) (hε : 0 ≤ ε) {S : Set ℝ} (hSm : MeasurableSet S) (hSv : volume S ≤ ENNReal.ofReal ε)
    {X a : ℝ → ι → ℝ} {f1 f2 : ℝ → ℝ} {J : ι → Fin d → ℝ} {x : ι → ℝ}
    (hx : ∀ i, x i = (∫ s in Set.Icc 0 t, a s) i + ∑ j, J i j)
    (ha : ∀ s, ‖a s‖ ≤ L * ‖X s‖ + f1 s + f2 s)
    (hf1 : ∀ s, 0 ≤ f1 s) (hf2 : ∀ s, 0 ≤ f2 s)
    (hf2S : ∀ s ∈ Set.Icc 0 t, s ∉ S → f2 s = 0)
    (mX : AEStronglyMeasurable X (volume.restrict (Set.Icc 0 t)))
    (m1 : AEStronglyMeasurable f1 (volume.restrict (Set.Icc 0 t)))
    (m2 : AEStronglyMeasurable f2 (volume.restrict (Set.Icc 0 t)))
    (iX : IntegrableOn (fun s => ‖X s‖ ^ (m + 1)) (Set.Icc 0 t))
    (i1 : IntegrableOn (fun s => f1 s ^ (m + 1)) (Set.Icc 0 t))
    (i2 : IntegrableOn (fun s => f2 s ^ (m + 1)) (Set.Icc 0 t)) :
    ‖x‖ ^ (m + 1) ≤ 8 ^ m * (t ^ m * (L ^ (m + 1) * (∫ s in Set.Icc 0 t, ‖X s‖ ^ (m + 1))
        + ∫ s in Set.Icc 0 t, f1 s ^ (m + 1)) + ε ^ m * ∫ s in Set.Icc 0 t, f2 s ^ (m + 1))
      + 2 ^ m * ((Fintype.card ι * d : ℕ) : ℝ) ^ m * ∑ i, ∑ j, |J i j| ^ (m + 1) := by
  have hfin : volume (Set.Icc (0:ℝ) t) < ⊤ := measure_Icc_lt_top
  haveI : IsFiniteMeasure (volume.restrict (Set.Icc (0:ℝ) t)) :=
    isFiniteMeasure_restrict.2 hfin.ne
  have iX1 : IntegrableOn (fun s => ‖X s‖) (Set.Icc 0 t) :=
    int_of_int_pow (ae_of_all _ fun _ => norm_nonneg _) mX.norm (by omega) iX
  have if1 : IntegrableOn f1 (Set.Icc 0 t) := int_of_int_pow (ae_of_all _ hf1) m1 (by omega) i1
  have if2 : IntegrableOn f2 (Set.Icc 0 t) := int_of_int_pow (ae_of_all _ hf2) m2 (by omega) i2
  set I := ‖∫ s in Set.Icc 0 t, a s‖ with hIdef
  set I1 := ∫ s in Set.Icc 0 t, (L * ‖X s‖ + f1 s) with hI1def
  set I2 := ∫ s in Set.Icc 0 t ∩ S, f2 s with hI2def
  set IX := ∫ s in Set.Icc 0 t, ‖X s‖ ^ (m + 1) with hIX
  set IF1 := ∫ s in Set.Icc 0 t, f1 s ^ (m + 1) with hIF1
  set IF2 := ∫ s in Set.Icc 0 t ∩ S, f2 s ^ (m + 1) with hIF2
  set SJ := ∑ i, ∑ j, |J i j| with hSJ
  have hI : I ≤ I1 + I2 := by
    calc I ≤ ∫ s in Set.Icc 0 t, ‖a s‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Set.Icc 0 t, (L * ‖X s‖ + f1 s + f2 s) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (((iX1.const_mul L).add if1).add if2) (ae_of_all _ ha)
      _ = I1 + ∫ s in Set.Icc 0 t, f2 s := integral_add ((iX1.const_mul L).add if1) if2
      _ = I1 + I2 := by
          rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
            Set.inter_subset_left (fun s hs => hf2S s hs.1 (fun h => hs.2 ⟨hs.1, h⟩))]
  have hxle : ‖x‖ ≤ I + SJ := by
    have hxe : x = (∫ s in Set.Icc 0 t, a s) + fun i => ∑ j, J i j :=
      funext fun i => by simp [hx i]
    rw [hxe]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    exact (norm_le_sum _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
  have hI0 : 0 ≤ I := norm_nonneg _
  have hI1 : 0 ≤ I1 := integral_nonneg fun s => add_nonneg (mul_nonneg hL (norm_nonneg _)) (hf1 s)
  have hI2 : 0 ≤ I2 := integral_nonneg fun s => hf2 s
  have hJ0 : 0 ≤ SJ := by positivity
  have hIX0 : 0 ≤ IX := integral_nonneg fun s => by positivity
  have hIF10 : 0 ≤ IF1 := integral_nonneg fun s => pow_nonneg (hf1 s) _
  have hIF20 : 0 ≤ IF2 := integral_nonneg fun s => pow_nonneg (hf2 s) _

  have hmLf : AEStronglyMeasurable (fun s => L * ‖X s‖ + f1 s) (volume.restrict (Set.Icc 0 t)) :=
    (mX.norm.const_mul L).add m1
  have hpow : ∀ s, (L * ‖X s‖ + f1 s) ^ (m + 1) ≤
      2 ^ m * (L ^ (m + 1) * ‖X s‖ ^ (m + 1) + f1 s ^ (m + 1)) := fun s => by
    have := pow_add_le (mul_nonneg hL (norm_nonneg (X s))) (hf1 s) m
    rwa [mul_pow] at this
  have iLf : IntegrableOn (fun s => (L * ‖X s‖ + f1 s) ^ (m + 1)) (Set.Icc 0 t) := by
    refine Integrable.mono' (((iX.const_mul (L ^ (m + 1))).add i1).const_mul (2 ^ m))
      (hmLf.pow _) (ae_of_all _ fun s => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (add_nonneg (mul_nonneg hL (norm_nonneg _)) (hf1 s)) _)]
    exact hpow s
  have hJ1 : I1 ^ (m + 1) ≤ t ^ m * (2 ^ m * (L ^ (m + 1) * IX + IF1)) := by
    have h1 := jensen_set measurableSet_Icc hfin
      (fun s _ => add_nonneg (mul_nonneg hL (norm_nonneg (X s))) (hf1 s)) hmLf m iLf
    rw [Real.volume_real_Icc_of_le ht, sub_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht _))
    calc ∫ s in Set.Icc 0 t, (L * ‖X s‖ + f1 s) ^ (m + 1)
        ≤ ∫ s in Set.Icc 0 t, 2 ^ m * (L ^ (m + 1) * ‖X s‖ ^ (m + 1) + f1 s ^ (m + 1)) :=
          integral_mono iLf (((iX.const_mul _).add i1).const_mul _) hpow
      _ = 2 ^ m * (L ^ (m + 1) * IX + IF1) := by
          rw [integral_const_mul, integral_add (iX.const_mul _) i1, integral_const_mul]
  have hJ2 : I2 ^ (m + 1) ≤ ε ^ m * IF2 := by
    have hS' : volume (Set.Icc 0 t ∩ S) < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.inter_subset_left) hfin
    have h1 := jensen_set (measurableSet_Icc.inter hSm) hS' (fun s _ => hf2 s)
      (m2.mono_set Set.inter_subset_left) m (i2.mono_set Set.inter_subset_left)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hIF20)
    refine pow_le_pow_left₀ measureReal_nonneg ?_ _
    rw [measureReal_def]
    calc (volume (Set.Icc 0 t ∩ S)).toReal ≤ (ENNReal.ofReal ε).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top
            ((measure_mono Set.inter_subset_right).trans hSv)
      _ = ε := ENNReal.toReal_ofReal hε
  have hIF2eq : IF2 = ∫ s in Set.Icc 0 t, f2 s ^ (m + 1) :=
    (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc Set.inter_subset_left
      (fun s hs => by rw [hf2S s hs.1 (fun h => hs.2 ⟨hs.1, h⟩)]; simp)).symm
  have h8 : (8:ℝ) ^ m = 2 ^ m * 2 ^ m * 2 ^ m := by
    rw [← mul_pow, ← mul_pow]; norm_num
  have h44 : (2:ℝ) ^ m * 2 ^ m ≤ 8 ^ m := by
    rw [h8]; nlinarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := m),
      pow_pos (show (0:ℝ) < 2 by norm_num) m]
  calc ‖x‖ ^ (m + 1) ≤ (I + SJ) ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg _) hxle _
    _ ≤ 2 ^ m * (I ^ (m + 1) + SJ ^ (m + 1)) := pow_add_le hI0 hJ0 m
    _ ≤ 2 ^ m * ((I1 + I2) ^ (m + 1) +
          ((Fintype.card ι * d : ℕ) : ℝ) ^ m * ∑ i, ∑ j, |J i j| ^ (m + 1)) := by
        have hs := sumsum_pow_le (fun i j => |J i j|) (fun i j => abs_nonneg _) m
        simp only [Fintype.card_fin] at hs
        have hI' : I ^ (m + 1) ≤ (I1 + I2) ^ (m + 1) := pow_le_pow_left₀ hI0 hI _
        exact mul_le_mul_of_nonneg_left (add_le_add hI' hs) (by positivity)
    _ ≤ 2 ^ m * (2 ^ m * (I1 ^ (m + 1) + I2 ^ (m + 1)) +
          ((Fintype.card ι * d : ℕ) : ℝ) ^ m * ∑ i, ∑ j, |J i j| ^ (m + 1)) := by
        gcongr; exact pow_add_le hI1 hI2 m
    _ ≤ 2 ^ m * (2 ^ m * (t ^ m * (2 ^ m * (L ^ (m + 1) * IX + IF1)) + ε ^ m * IF2) +
          ((Fintype.card ι * d : ℕ) : ℝ) ^ m * ∑ i, ∑ j, |J i j| ^ (m + 1)) := by
        gcongr
    _ = 8 ^ m * (t ^ m * (L ^ (m + 1) * IX + IF1)) + (2 ^ m * 2 ^ m) * (ε ^ m * IF2) +
          2 ^ m * ((Fintype.card ι * d : ℕ) : ℝ) ^ m * ∑ i, ∑ j, |J i j| ^ (m + 1) := by
        rw [h8]; ring
    _ ≤ 8 ^ m * (t ^ m * (L ^ (m + 1) * IX + IF1)) + 8 ^ m * (ε ^ m * IF2) +
          2 ^ m * ((Fintype.card ι * d : ℕ) : ℝ) ^ m * ∑ i, ∑ j, |J i j| ^ (m + 1) := by
        gcongr
    _ = _ := by rw [← hIF2eq]; ring

end Path

section Gm

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem ind_int {S : Set ℝ} (hSm : MeasurableSet S) {ε c t : ℝ} (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (hSv : volume S ≤ ENNReal.ofReal ε) :
    ∫ s in Set.Icc 0 t, S.indicator (fun _ => c) s ≤ ε * c := by
  rw [integral_indicator hSm, setIntegral_const, smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  rw [measureReal_def, Measure.restrict_apply hSm]
  calc (volume (S ∩ Set.Icc 0 t)).toReal ≤ (ENNReal.ofReal ε).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono Set.inter_subset_left).trans hSv)
    _ = ε := ENNReal.toReal_ofReal hε

theorem rpow_le_one_add {x : ℝ} (hx : 0 ≤ x) {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    x ^ e ≤ 1 + x := by
  rcases le_or_gt x 1 with h | h
  · have := Real.rpow_le_one hx h he0; linarith
  · have := Real.rpow_le_rpow_of_exponent_le h.le he1
    rw [Real.rpow_one] at this; linarith

theorem lint_eq_ofReal {F : Ω → ℝ} {n : ℕ} (hF : Integrable (fun ω => |F ω| ^ n) P) :
    ∫⁻ ω, ‖F ω‖ₑ ^ n ∂P = ENNReal.ofReal (∫ ω, |F ω| ^ n ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal hF
    (ae_of_all _ fun ω => by simp only [Pi.zero_apply]; positivity)]
  refine lintegral_congr fun ω => ?_
  rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_pow (abs_nonneg _)]

theorem mom3 {F X h1 h2 : Ω → ℝ} {L : ℝ} (hL : 0 ≤ L) (m : ℕ)
    (hX0 : ∀ ω, 0 ≤ X ω) (h10 : ∀ ω, 0 ≤ h1 ω) (h20 : ∀ ω, 0 ≤ h2 ω)
    (hFm : AEStronglyMeasurable F P)
    (iX : Integrable (fun ω => X ω ^ (m + 1)) P) (i1 : Integrable (fun ω => h1 ω ^ (m + 1)) P)
    (i2 : Integrable (fun ω => h2 ω ^ (m + 1)) P)
    (hF : ∀ ω, |F ω| ≤ L * X ω + h1 ω + h2 ω) :
    Integrable (fun ω => |F ω| ^ (m + 1)) P ∧
      ∫ ω, |F ω| ^ (m + 1) ∂P ≤ 3 ^ m * (L ^ (m + 1) * ∫ ω, X ω ^ (m + 1) ∂P
        + ∫ ω, h1 ω ^ (m + 1) ∂P + ∫ ω, h2 ω ^ (m + 1) ∂P) := by
  have hb : ∀ ω, |F ω| ^ (m + 1) ≤
      3 ^ m * (L ^ (m + 1) * X ω ^ (m + 1) + h1 ω ^ (m + 1) + h2 ω ^ (m + 1)) := by
    intro ω
    calc |F ω| ^ (m + 1) ≤ (L * X ω + h1 ω + h2 ω) ^ (m + 1) :=
          pow_le_pow_left₀ (abs_nonneg _) (hF ω) _
      _ ≤ _ := by
        have := pow_add3_le (mul_nonneg hL (hX0 ω)) (h10 ω) (h20 ω) m
        rwa [mul_pow] at this
  have hint : Integrable (fun ω => 3 ^ m * (L ^ (m + 1) * X ω ^ (m + 1) + h1 ω ^ (m + 1)
      + h2 ω ^ (m + 1))) P :=
    (((iX.const_mul _).add i1).add i2).const_mul _
  have hFi : Integrable (fun ω => |F ω| ^ (m + 1)) P := by
    refine Integrable.mono' hint ?_ (ae_of_all _ fun ω => ?_)
    · exact (continuous_abs.pow (m + 1)).comp_aestronglyMeasurable hFm
    · rw [Real.norm_of_nonneg (by positivity)]; exact hb ω
  refine ⟨hFi, (integral_mono hFi hint hb).trans (le_of_eq ?_)⟩
  have i12 : Integrable (fun ω => L ^ (m + 1) * X ω ^ (m + 1) + h1 ω ^ (m + 1)) P :=
    (iX.const_mul _).add i1
  rw [integral_const_mul, integral_add i12 i2, integral_add (iX.const_mul _) i1, integral_const_mul]

theorem int_comb {α : Type*} [MeasurableSpace α] {μ : Measure α} {ι κ : Type*} [Fintype ι]
    [Fintype κ] {F1 F2 F3 : α → ℝ} {G : ι → κ → α → ℝ} (i1 : Integrable F1 μ)
    (i2 : Integrable F2 μ) (i3 : Integrable F3 μ) (iG : ∀ i j, Integrable (G i j) μ)
    (a1 b1 c1 d1 k1 : ℝ) :
    ∫ ω, (a1 * (b1 * (c1 * F1 ω + F2 ω) + d1 * F3 ω) + k1 * ∑ i, ∑ j, G i j ω) ∂μ =
      a1 * (b1 * (c1 * ∫ ω, F1 ω ∂μ + ∫ ω, F2 ω ∂μ) + d1 * ∫ ω, F3 ω ∂μ)
        + k1 * ∑ i, ∑ j, ∫ ω, G i j ω ∂μ := by
  have iS : ∀ i, Integrable (fun ω => ∑ j, G i j ω) μ := fun i =>
    integrable_finsetSum _ fun j _ => iG i j
  have e1 : ∫ ω, (c1 * F1 ω + F2 ω) ∂μ = c1 * ∫ ω, F1 ω ∂μ + ∫ ω, F2 ω ∂μ := by
    rw [integral_add (i1.const_mul c1) i2, integral_const_mul]
  have e2 : ∫ ω, (b1 * (c1 * F1 ω + F2 ω) + d1 * F3 ω) ∂μ =
      b1 * (c1 * ∫ ω, F1 ω ∂μ + ∫ ω, F2 ω ∂μ) + d1 * ∫ ω, F3 ω ∂μ := by
    have i12 : Integrable (fun ω => b1 * (c1 * F1 ω + F2 ω)) μ :=
      ((i1.const_mul c1).add i2).const_mul b1
    rw [integral_add i12 (i3.const_mul d1), integral_const_mul, integral_const_mul, e1]
  have e3 : ∫ ω, ∑ i, ∑ j, G i j ω ∂μ = ∑ i, ∑ j, ∫ ω, G i j ω ∂μ := by
    rw [integral_finsetSum _ fun i _ => iS i]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => iG i j
  have i123 : Integrable (fun ω => a1 * (b1 * (c1 * F1 ω + F2 ω) + d1 * F3 ω)) μ :=
    ((((i1.const_mul c1).add i2).const_mul b1).add (i3.const_mul d1)).const_mul a1
  have iSS : Integrable (fun ω => k1 * ∑ i, ∑ j, G i j ω) μ :=
    (integrable_finsetSum _ fun i _ => iS i).const_mul k1
  rw [integral_add i123 iSS, integral_const_mul, integral_const_mul, e2, e3]

theorem gm_J (hB : IsStdBrownian P B) {T : ℝ≥0} {j : Fin d} {H J : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J)
    (r : ℕ) {t : ℝ≥0} (ht : t ≤ T) {S : Set ℝ} (hSm : MeasurableSet S) {ε : ℝ} (hε : 0 ≤ ε)
    (hSv : volume S ≤ ENNReal.ofReal ε)
    {Φ : ℝ → ℝ} (hΦ0 : ∀ s, 0 ≤ Φ s) (hΦi : IntegrableOn Φ (Set.Icc 0 T)) {Bc : ℝ}
    (hBc : 0 ≤ Bc)
    (hH : ∀ s ∈ Set.Icc (0:ℝ) T,
      ∫ ω, |H s.toNNReal ω| ^ (2 * (r + 1)) ∂P ≤ Φ s + S.indicator (fun _ => Bc) s)
    (hLmF : LmF (brownianFiltration hB) P T (2 * (r + 1)) H) :
    ∫ ω, |J t ω| ^ (2 * (r + 1)) ∂P ≤
      momC (r + 1) ^ (r + 1) * 2 ^ r *
        ((t:ℝ) ^ r * (∫ s in Set.Icc 0 (t:ℝ), Φ s) + ε ^ (r + 1) * Bc) := by
  have hmom := ito_moment hB hJ (r + 1) (by omega) hLmF ht
  set e : ℝ := 1 / ((r + 1 : ℕ) : ℝ) with he
  have he_pos : 0 < e := by positivity
  have he0 : 0 ≤ e := he_pos.le
  have he1 : e ≤ 1 := by
    rw [he]; exact div_le_one_of_le₀ (by norm_cast; omega) (by positivity)
  have hΦi' : IntegrableOn Φ (Set.Icc 0 (t:ℝ)) :=
    hΦi.mono_set (Set.Icc_subset_Icc_right (by exact_mod_cast ht))
  have hfin : volume (Set.Icc (0:ℝ) t) < ⊤ := measure_Icc_lt_top
  haveI : IsFiniteMeasure (volume.restrict (Set.Icc (0:ℝ) t)) :=
    isFiniteMeasure_restrict.2 hfin.ne
  have hΦe_m : AEStronglyMeasurable (fun s => Φ s ^ e) (volume.restrict (Set.Icc 0 (t:ℝ))) :=
    (hΦi'.aestronglyMeasurable.aemeasurable.pow_const e).aestronglyMeasurable
  have hΦe_i : IntegrableOn (fun s => Φ s ^ e) (Set.Icc 0 (t:ℝ)) :=
    Integrable.mono' ((integrable_const 1).add hΦi') hΦe_m (ae_of_all _ fun s => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hΦ0 s) e)]
      exact rpow_le_one_add (hΦ0 s) he0 he1)
  have hind_i : IntegrableOn (S.indicator (fun _ => Bc ^ e)) (Set.Icc 0 (t:ℝ)) :=
    (integrable_const _).indicator hSm
  have h1 : ∫ s in Set.Icc 0 (t:ℝ), (∫ ω, |H s.toNNReal ω| ^ (2 * (r + 1)) ∂P) ^ e
      ≤ (∫ s in Set.Icc 0 (t:ℝ), Φ s ^ e) + ε * Bc ^ e := by
    calc _ ≤ ∫ s in Set.Icc 0 (t:ℝ), (Φ s ^ e + S.indicator (fun _ => Bc ^ e) s) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun s =>
            Real.rpow_nonneg (integral_nonneg fun ω => by positivity) e) (hΦe_i.add hind_i) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          have hsT : s ∈ Set.Icc (0:ℝ) T := ⟨hs.1, hs.2.trans (by exact_mod_cast ht)⟩
          calc (∫ ω, |H s.toNNReal ω| ^ (2 * (r + 1)) ∂P) ^ e
              ≤ (Φ s + S.indicator (fun _ => Bc) s) ^ e :=
                Real.rpow_le_rpow (integral_nonneg fun ω => by positivity) (hH s hsT) he0
            _ ≤ Φ s ^ e + (S.indicator (fun _ => Bc) s) ^ e :=
                Real.rpow_add_le_add_rpow (hΦ0 s) (Set.indicator_nonneg (fun _ _ => hBc) s)
                  he0 he1
            _ = Φ s ^ e + S.indicator (fun _ => Bc ^ e) s := by
                by_cases hsS : s ∈ S
                · simp [Set.indicator_of_mem hsS]
                · simp [Set.indicator_of_notMem hsS, Real.zero_rpow he_pos.ne']
      _ = (∫ s in Set.Icc 0 (t:ℝ), Φ s ^ e)
            + ∫ s in Set.Icc 0 (t:ℝ), S.indicator (fun _ => Bc ^ e) s :=
          integral_add hΦe_i hind_i
      _ ≤ _ := add_le_add le_rfl (ind_int hSm hε (Real.rpow_nonneg hBc e) hSv)
  have hpowe : ∀ s, (Φ s ^ e) ^ (r + 1) = Φ s := fun s => by
    rw [he, one_div]; exact Real.rpow_inv_natCast_pow (hΦ0 s) (by omega)
  have h2 : (∫ s in Set.Icc 0 (t:ℝ), Φ s ^ e) ^ (r + 1) ≤
      (t:ℝ) ^ r * ∫ s in Set.Icc 0 (t:ℝ), Φ s := by
    have := jensen_set measurableSet_Icc hfin (fun s _ => Real.rpow_nonneg (hΦ0 s) e) hΦe_m r
      (by simp only [hpowe]; exact hΦi')
    simp only [hpowe] at this
    rwa [Real.volume_real_Icc_of_le (NNReal.coe_nonneg t), sub_zero] at this
  set X := ∫ s in Set.Icc 0 (t:ℝ), Φ s ^ e with hXdef
  set EJ := ∫ ω, |J t ω| ^ (2 * (r + 1)) ∂P with hEJdef
  have hEJ0 : 0 ≤ EJ := integral_nonneg fun ω => by positivity
  have hX0 : 0 ≤ X := integral_nonneg fun s => Real.rpow_nonneg (hΦ0 s) e
  have hmomC : 0 < momC (r + 1) := by unfold momC; positivity
  have hEJ : EJ = (EJ ^ e) ^ (r + 1) := by
    rw [he, one_div, Real.rpow_inv_natCast_pow hEJ0 (by omega)]
  have hBe : (Bc ^ e) ^ (r + 1) = Bc := by
    rw [he, one_div, Real.rpow_inv_natCast_pow hBc (by omega)]
  calc EJ = (EJ ^ e) ^ (r + 1) := hEJ
    _ ≤ (momC (r + 1) * (X + ε * Bc ^ e)) ^ (r + 1) := by
        refine pow_le_pow_left₀ (Real.rpow_nonneg hEJ0 e) (hmom.trans ?_) _
        exact mul_le_mul_of_nonneg_left h1 hmomC.le
    _ = momC (r + 1) ^ (r + 1) * (X + ε * Bc ^ e) ^ (r + 1) := mul_pow _ _ _
    _ ≤ momC (r + 1) ^ (r + 1) * (2 ^ r * (X ^ (r + 1) + (ε * Bc ^ e) ^ (r + 1))) := by
        gcongr; exact pow_add_le hX0 (mul_nonneg hε (Real.rpow_nonneg hBc e)) r
    _ ≤ momC (r + 1) ^ (r + 1) * (2 ^ r * ((t:ℝ) ^ r * (∫ s in Set.Icc 0 (t:ℝ), Φ s)
          + ε ^ (r + 1) * Bc)) := by
        rw [mul_pow, hBe]; gcongr
    _ = _ := by ring

end Gm

section Gm2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem sec_aesm {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {x : ℝ≥0 → Ω → E} (hx : IsStronglyProgressive 𝓕 x) {t T : ℝ≥0} (htT : t ≤ T) (ω : Ω) :
    AEStronglyMeasurable (fun s : ℝ => x s.toNNReal ω) (volume.restrict (Set.Icc 0 (t:ℝ))) := by
  refine ((prog_sm hx T).comp_measurable
    (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  simp only [Function.comp, id, min_eq_left (toNNReal_le_of_mem hs htT)]

theorem not_spike {τ : ℝ≥0} {ε s : ℝ} (hs : 0 ≤ s) (hsS : s ∉ Set.Icc (τ:ℝ) (τ + ε)) :
    ¬ (τ ≤ s.toNNReal ∧ ((s.toNNReal : ℝ≥0) : ℝ) ≤ τ + ε) := by
  rintro ⟨h1, h2⟩
  apply hsS
  rw [Real.coe_toNNReal s hs] at h2
  refine ⟨?_, h2⟩
  have := NNReal.coe_le_coe.2 h1
  rwa [Real.coe_toNNReal s hs] at this

theorem v_prog_lintegral_le {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → E} (hX : IsStronglyProgressive 𝓕 X) (T : ℝ≥0) (ν : Measure Ω) [SFinite ν]
    (m : ℕ) (M : ℝ≥0∞) (hM : ∀ t ≤ T, ∫⁻ ω, ‖X t ω‖ₑ ^ m ∂ν ≤ M) :
    ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ₑ ^ m ∂volume ∂ν ≤ M * ENNReal.ofReal T := by
  have hm : AEMeasurable (fun q : ℝ × Ω => ‖X q.1.toNNReal q.2‖ₑ ^ m)
      ((volume.restrict (Set.Icc (0 : ℝ) T)).prod ν) :=
    (prog_aesm hX le_rfl ν).enorm.pow_const _
  rw [← lintegral_prod_symm _ hm, lintegral_prod _ hm]
  calc ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖X s.toNNReal ω‖ₑ ^ m ∂ν
      ≤ ∫⁻ s in Set.Icc (0 : ℝ) T, M := by
        refine setLIntegral_mono' measurableSet_Icc (fun s hs => hM _ ?_)
        rw [Real.toNNReal_le_iff_le_coe]; exact hs.2
    _ = M * ENNReal.ofReal T := by simp

theorem gm (hB : IsStdBrownian P B) {ι : Type*} [Fintype ι] (T : ℝ≥0) (L : ℝ) (hL : 0 ≤ L)
    (q : ℕ) (hq : 1 ≤ q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (τ : ℝ≥0) (ε : ℝ), 0 < ε →
      ∀ (x a : ℝ≥0 → Ω → ι → ℝ) (c : Fin d → ℝ≥0 → Ω → ι → ℝ)
        (f1 f2 : ℝ≥0 → Ω → ℝ) (h1 h2 : Fin d → ℝ≥0 → Ω → ℝ) (A1 A2 B1 B2 : ℝ),
      IsItoProcess (brownianFiltration hB) P T B 0 a c x →
      MomBdd P T (2 * q) x →
      IsStronglyProgressive (brownianFiltration hB) f1 →
      IsStronglyProgressive (brownianFiltration hB) f2 →
      (∀ j, IsStronglyProgressive (brownianFiltration hB) (h1 j)) →
      (∀ j, IsStronglyProgressive (brownianFiltration hB) (h2 j)) →
      (∀ s ω, 0 ≤ f1 s ω) → (∀ s ω, 0 ≤ f2 s ω) →
      (∀ j s ω, 0 ≤ h1 j s ω) → (∀ j s ω, 0 ≤ h2 j s ω) →
      (∀ s ω, ¬ (τ ≤ s ∧ (s : ℝ) ≤ τ + ε) → f2 s ω = 0) →
      (∀ j s ω, ¬ (τ ≤ s ∧ (s : ℝ) ≤ τ + ε) → h2 j s ω = 0) →
      (∀ s ω, ‖a s ω‖ ≤ L * ‖x s ω‖ + f1 s ω + f2 s ω) →
      (∀ j s ω, ‖c j s ω‖ ≤ L * ‖x s ω‖ + h1 j s ω + h2 j s ω) →
      0 ≤ A1 → 0 ≤ A2 → 0 ≤ B1 → 0 ≤ B2 →
      (∀ s ≤ T, Integrable (fun ω => f1 s ω ^ (2 * q)) P ∧ ∫ ω, f1 s ω ^ (2 * q) ∂P ≤ A1) →
      (∀ s ≤ T, Integrable (fun ω => f2 s ω ^ (2 * q)) P ∧ ∫ ω, f2 s ω ^ (2 * q) ∂P ≤ A2) →
      (∀ j, ∀ s ≤ T, Integrable (fun ω => h1 j s ω ^ (2 * q)) P ∧
        ∫ ω, h1 j s ω ^ (2 * q) ∂P ≤ B1) →
      (∀ j, ∀ s ≤ T, Integrable (fun ω => h2 j s ω ^ (2 * q)) P ∧
        ∫ ω, h2 j s ω ^ (2 * q) ∂P ≤ B2) →
      ∀ t ≤ T, ∫ ω, ‖x t ω‖ ^ (2 * q) ∂P ≤ K * (A1 + ε ^ (2 * q) * A2 + B1 + ε ^ q * B2) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, 2 * (r + 1) = m + 1 := ⟨2 * r + 1, by ring⟩
  set N : ℝ := ((Fintype.card ι * d : ℕ) : ℝ) with hN
  set C1 : ℝ := momC (r + 1) ^ (r + 1) * 2 ^ r with hC1
  set W : ℝ := 2 ^ m * N ^ m * N * C1 with hW
  set c1 : ℝ := 8 ^ m * (T:ℝ) ^ m * L ^ (m + 1) + W * (T:ℝ) ^ r * 3 ^ m * L ^ (m + 1) with hc1
  set Kc : ℝ := 8 ^ m * ((T:ℝ) ^ (m + 1) + 1) + W * 3 ^ m * ((T:ℝ) ^ (r + 1) + 1) with hKc
  have hmomC : 0 < momC (r + 1) := by unfold momC; positivity
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hC10 : 0 ≤ C1 := by positivity
  have hW0 : 0 ≤ W := by positivity
  have hc10 : 0 ≤ c1 := by positivity
  have hKc0 : 0 ≤ Kc := by positivity
  refine ⟨Kc * Real.exp (c1 * T), by positivity, ?_⟩
  intro τ ε hε x a c f1 f2 h1 h2 A1 A2 B1 B2 hX hxm hf1p hf2p hh1p hh2p hf10 hf20 hh10 hh20
    hf2s hh2s ha hc hA10 hA20 hB10 hB20 hA1 hA2 hB1 hB2
  rw [hm] at hxm hA1 hA2 hB1 hB2
  rw [hm]
  obtain ⟨hxp, -, J, hJ, hrep⟩ := hX
  obtain ⟨Sx, hSx0, hSx⟩ := momBdd_bound hxp hxm
  set Sg : ℝ := A1 + ε ^ (m + 1) * A2 + B1 + ε ^ (r + 1) * B2 with hSg
  have hSg0 : 0 ≤ Sg := by positivity

  set g : ℝ → ℝ := fun s => ∫ ω, ‖x (min s.toNNReal T) ω‖ ^ (m + 1) ∂P with hg
  have hg_eq : ∀ s ∈ Set.Icc (0:ℝ) T, g s = ∫ ω, ‖x s.toNNReal ω‖ ^ (m + 1) ∂P := by
    intro s hs; simp only [hg, min_eq_left (toNNReal_le_of_mem hs le_rfl)]
  have hg0 : ∀ s, 0 ≤ g s := fun s => integral_nonneg fun ω => by positivity
  have hgM : ∀ s, g s ≤ Sx := fun s => (hSx _ (min_le_right _ _)).2
  have hgm : Measurable g :=
    ((prog_sm (x := fun s ω => ‖x s ω‖ ^ (m + 1)) (fun i => (hxp i).norm.pow (m + 1))
      T).integral_prod_right' (ν := P)).measurable
  haveI : IsFiniteMeasure (volume.restrict (Set.Icc (0:ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  have hgi : IntegrableOn g (Set.Icc 0 T) :=
    Integrable.mono' (integrable_const Sx) hgm.aestronglyMeasurable
      (ae_of_all _ fun s => by rw [Real.norm_of_nonneg (hg0 s)]; exact hgM s)

  set S : Set ℝ := Set.Icc (τ:ℝ) (τ + ε) with hS
  have hSm : MeasurableSet S := measurableSet_Icc
  have hSv : volume S ≤ ENNReal.ofReal ε := by rw [hS, Real.volume_Icc, add_sub_cancel_left]

  have hcm : ∀ j i, ∀ s ≤ T, Integrable (fun ω => |c j s ω i| ^ (m + 1)) P ∧
      ∫ ω, |c j s ω i| ^ (m + 1) ∂P ≤ 3 ^ m * (L ^ (m + 1) * ∫ ω, ‖x s ω‖ ^ (m + 1) ∂P
        + ∫ ω, h1 j s ω ^ (m + 1) ∂P + ∫ ω, h2 j s ω ^ (m + 1) ∂P) := by
    intro j i s hs
    have hcp : IsStronglyProgressive (brownianFiltration hB) (fun s ω => c j s ω i) :=
      (hJ i j).1.1
    exact mom3 hL m (fun ω => norm_nonneg _) (fun ω => hh10 j s ω) (fun ω => hh20 j s ω)
      ((hcp.stronglyAdapted s).mono ((brownianFiltration hB).le s)).aestronglyMeasurable
      (hSx s hs).1 (hB1 j s hs).1 (hB2 j s hs).1
      (fun ω => (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (c j s ω) i :
        |c j s ω i| ≤ ‖c j s ω‖).trans (hc j s ω))
  have hLmF : ∀ i j, LmF (brownianFiltration hB) P T (2 * (r + 1)) (fun s ω => c j s ω i) := by
    intro i j
    refine ⟨(hJ i j).1.1, ?_⟩
    rw [hm]
    refine lt_of_le_of_lt (v_prog_lintegral_le (hJ i j).1.1 T P (m + 1)
      (ENNReal.ofReal (3 ^ m * (L ^ (m + 1) * Sx + B1 + B2))) fun s hs => ?_)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    obtain ⟨hi, hle⟩ := hcm j i s hs
    rw [lint_eq_ofReal hi]
    refine ENNReal.ofReal_le_ofReal (hle.trans ?_)
    gcongr
    · exact (hSx s hs).2
    · exact (hB1 j s hs).2
    · exact (hB2 j s hs).2

  have key : ∀ t : ℝ≥0, t ≤ T →
      ∫ ω, ‖x t ω‖ ^ (m + 1) ∂P ≤ Kc * Sg + c1 * ∫ s in Set.Icc 0 (t:ℝ), g s := by
    intro t ht
    have htR : (t:ℝ) ≤ T := by exact_mod_cast ht
    have ht0 : (0:ℝ) ≤ t := NNReal.coe_nonneg t
    have hgi_t : IntegrableOn g (Set.Icc 0 (t:ℝ)) := hgi.mono_set (Set.Icc_subset_Icc_right htR)
    have iXp : Integrable (fun q : ℝ × Ω => ‖x q.1.toNNReal q.2‖ ^ (m + 1))
        ((volume.restrict (Set.Icc (0:ℝ) t)).prod P) :=
      integrable_of_unif (F := fun s ω => ‖x s ω‖ ^ (m + 1)) (fun i => (hxp i).norm.pow _) ht
        (fun s hs => ⟨(hSx s hs).1, by simp only [norm_pow, norm_norm]; exact (hSx s hs).2⟩)
    have i1p : Integrable (fun q : ℝ × Ω => f1 q.1.toNNReal q.2 ^ (m + 1))
        ((volume.restrict (Set.Icc (0:ℝ) t)).prod P) :=
      integrable_of_unif (F := fun s ω => f1 s ω ^ (m + 1)) (fun i => (hf1p i).pow _) ht
        (fun s hs => ⟨(hA1 s hs).1, (integral_congr_ae (ae_of_all _ fun ω =>
          Real.norm_of_nonneg (pow_nonneg (hf10 s ω) _))).trans_le (hA1 s hs).2⟩)
    have i2p : Integrable (fun q : ℝ × Ω => f2 q.1.toNNReal q.2 ^ (m + 1))
        ((volume.restrict (Set.Icc (0:ℝ) t)).prod P) :=
      integrable_of_unif (F := fun s ω => f2 s ω ^ (m + 1)) (fun i => (hf2p i).pow _) ht
        (fun s hs => ⟨(hA2 s hs).1, (integral_congr_ae (ae_of_all _ fun ω =>
          Real.norm_of_nonneg (pow_nonneg (hf20 s ω) _))).trans_le (hA2 s hs).2⟩)

    have hpath : ∀ᵐ ω ∂P, ‖x t ω‖ ^ (m + 1) ≤
        8 ^ m * ((t:ℝ) ^ m * (L ^ (m + 1) * (∫ s in Set.Icc 0 (t:ℝ), ‖x s.toNNReal ω‖ ^ (m + 1))
          + ∫ s in Set.Icc 0 (t:ℝ), f1 s.toNNReal ω ^ (m + 1))
          + ε ^ m * ∫ s in Set.Icc 0 (t:ℝ), f2 s.toNNReal ω ^ (m + 1))
        + 2 ^ m * N ^ m * ∑ i, ∑ j, |J i j t ω| ^ (m + 1) := by
      filter_upwards [hrep t ht, iXp.prod_left_ae, i1p.prod_left_ae, i2p.prod_left_ae]
        with ω hω iX i1 i2
      exact path_bound (ι := ι) (d := d) m hL ht0 hε.le hSm hSv
        (X := fun s => x s.toNNReal ω) (a := fun s => a s.toNNReal ω)
        (f1 := fun s => f1 s.toNNReal ω) (f2 := fun s => f2 s.toNNReal ω)
        (J := fun i j => J i j t ω) (x := x t ω)
        (fun i => by rw [hω.2 i]; simp) (fun s => ha _ _) (fun s => hf10 _ _)
        (fun s => hf20 _ _) (fun s hs hsS => hf2s _ _ (not_spike hs.1 hsS))
        (sec_aesm hxp ht ω) (sec_aesm hf1p ht ω) (sec_aesm hf2p ht ω) iX i1 i2

    have iIX : Integrable (fun ω => ∫ s in Set.Icc 0 (t:ℝ), ‖x s.toNNReal ω‖ ^ (m + 1)) P :=
      iXp.integral_prod_right
    have iI1 : Integrable (fun ω => ∫ s in Set.Icc 0 (t:ℝ), f1 s.toNNReal ω ^ (m + 1)) P :=
      i1p.integral_prod_right
    have iI2 : Integrable (fun ω => ∫ s in Set.Icc 0 (t:ℝ), f2 s.toNNReal ω ^ (m + 1)) P :=
      i2p.integral_prod_right
    have iJ : ∀ i j, Integrable (fun ω => |J i j t ω| ^ (m + 1)) P := fun i j => by
      have h := (ito_moment_memLp hB (hJ i j) (r + 1) (by omega) (hLmF i j) ht).integrable_norm_pow
        (by omega)
      rw [hm] at h
      simpa [Real.norm_eq_abs] using h
    have iR : Integrable (fun ω => 8 ^ m * ((t:ℝ) ^ m * (L ^ (m + 1) *
          (∫ s in Set.Icc 0 (t:ℝ), ‖x s.toNNReal ω‖ ^ (m + 1))
          + ∫ s in Set.Icc 0 (t:ℝ), f1 s.toNNReal ω ^ (m + 1))
          + ε ^ m * ∫ s in Set.Icc 0 (t:ℝ), f2 s.toNNReal ω ^ (m + 1))
        + 2 ^ m * N ^ m * ∑ i, ∑ j, |J i j t ω| ^ (m + 1)) P :=
      (((((iIX.const_mul (L ^ (m + 1))).add iI1).const_mul ((t:ℝ) ^ m)).add
        (iI2.const_mul (ε ^ m))).const_mul (8 ^ m)).add
        ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iJ i j).const_mul
          (2 ^ m * N ^ m))
    have hint := integral_mono_ae ((hSx t ht).1) iR hpath
    rw [int_comb iIX iI1 iI2 iJ] at hint

    have fX : ∫ ω, (∫ s in Set.Icc 0 (t:ℝ), ‖x s.toNNReal ω‖ ^ (m + 1)) ∂P =
        ∫ s in Set.Icc 0 (t:ℝ), g s := by
      rw [← integral_integral_swap (μ := volume.restrict (Set.Icc (0:ℝ) t)) (ν := P)
        (f := fun s ω => ‖x s.toNNReal ω‖ ^ (m + 1)) iXp]
      refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      exact (hg_eq s ⟨hs.1, hs.2.trans htR⟩).symm
    have f1b : ∫ ω, (∫ s in Set.Icc 0 (t:ℝ), f1 s.toNNReal ω ^ (m + 1)) ∂P ≤ t * A1 := by
      rw [← integral_integral_swap (μ := volume.restrict (Set.Icc (0:ℝ) t)) (ν := P)
        (f := fun s ω => f1 s.toNNReal ω ^ (m + 1)) i1p]
      calc _ ≤ ∫ s in Set.Icc 0 (t:ℝ), A1 :=
            integral_mono_of_nonneg (ae_of_all _ fun s => integral_nonneg fun ω =>
              pow_nonneg (hf10 _ _) _) (integrable_const A1) (by
                filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
                exact (hA1 _ (toNNReal_le_of_mem hs ht)).2)
        _ = t * A1 := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le ht0, sub_zero]
    have f2b : ∫ ω, (∫ s in Set.Icc 0 (t:ℝ), f2 s.toNNReal ω ^ (m + 1)) ∂P ≤ ε * A2 := by
      rw [← integral_integral_swap (μ := volume.restrict (Set.Icc (0:ℝ) t)) (ν := P)
        (f := fun s ω => f2 s.toNNReal ω ^ (m + 1)) i2p]
      calc _ ≤ ∫ s in Set.Icc 0 (t:ℝ), S.indicator (fun _ => A2) s :=
            integral_mono_of_nonneg (ae_of_all _ fun s => integral_nonneg fun ω =>
              pow_nonneg (hf20 _ _) _) ((integrable_const A2).indicator hSm) (by
                filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
                by_cases hsS : s ∈ S
                · rw [Set.indicator_of_mem hsS]
                  exact (hA2 _ (toNNReal_le_of_mem hs ht)).2
                · rw [Set.indicator_of_notMem hsS]
                  refine le_of_eq (integral_eq_zero_of_ae (ae_of_all _ fun ω => ?_))
                  simp [hf2s _ ω (not_spike hs.1 hsS)])
        _ ≤ ε * A2 := ind_int hSm hε.le hA20 hSv

    have hJb : ∀ i j, ∫ ω, |J i j t ω| ^ (m + 1) ∂P ≤
        C1 * ((t:ℝ) ^ r * (3 ^ m * (L ^ (m + 1) * (∫ s in Set.Icc 0 (t:ℝ), g s) + t * B1))
          + ε ^ (r + 1) * (3 ^ m * B2)) := by
      intro i j
      have hΦ0 : ∀ s, 0 ≤ 3 ^ m * (L ^ (m + 1) * g s + B1) := fun s => by
        have := hg0 s; positivity
      have hΦi : IntegrableOn (fun s => 3 ^ m * (L ^ (m + 1) * g s + B1)) (Set.Icc 0 T) :=
        ((hgi.const_mul _).add (integrable_const B1)).const_mul _
      have h := gm_J hB (hJ i j) r ht hSm hε.le hSv hΦ0 hΦi (Bc := 3 ^ m * B2) (by positivity)
        (fun s hs => by
          rw [hm]
          refine ((hcm j i s.toNNReal (toNNReal_le_of_mem hs le_rfl)).2).trans ?_
          rw [← hg_eq s hs]
          by_cases hsS : s ∈ S
          · rw [Set.indicator_of_mem hsS]
            have e1 := (hB1 j _ (toNNReal_le_of_mem hs le_rfl)).2
            have e2 := (hB2 j _ (toNNReal_le_of_mem hs le_rfl)).2
            calc _ ≤ 3 ^ m * (L ^ (m + 1) * g s + B1 + B2) := by gcongr
              _ = _ := by ring
          · rw [Set.indicator_of_notMem hsS]
            have h0 : ∫ ω, h2 j s.toNNReal ω ^ (m + 1) ∂P = 0 :=
              integral_eq_zero_of_ae (ae_of_all _ fun ω => by
                simp [hh2s j _ ω (not_spike hs.1 hsS)])
            have e1 := (hB1 j _ (toNNReal_le_of_mem hs le_rfl)).2
            rw [h0]
            calc _ ≤ 3 ^ m * (L ^ (m + 1) * g s + B1 + 0) := by gcongr
              _ = _ := by ring)
        (hLmF i j)
      rw [hm] at h
      refine h.trans (le_of_eq ?_)
      rw [integral_const_mul, integral_add (hgi_t.const_mul _) (integrable_const B1),
        integral_const_mul, setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le ht0,
        sub_zero]
    have hJs : ∑ i, ∑ j, ∫ ω, |J i j t ω| ^ (m + 1) ∂P ≤
        N * (C1 * ((t:ℝ) ^ r * (3 ^ m * (L ^ (m + 1) * (∫ s in Set.Icc 0 (t:ℝ), g s) + t * B1))
          + ε ^ (r + 1) * (3 ^ m * B2))) := by
      calc _ ≤ ∑ i : ι, ∑ j : Fin d, C1 * ((t:ℝ) ^ r * (3 ^ m * (L ^ (m + 1) *
              (∫ s in Set.Icc 0 (t:ℝ), g s) + t * B1)) + ε ^ (r + 1) * (3 ^ m * B2)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hJb i j
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hN]
          push_cast; ring
    rw [fX] at hint
    set G := ∫ s in Set.Icc 0 (t:ℝ), g s with hGdef
    have hG0 : 0 ≤ G := integral_nonneg hg0
    have hI1 : 0 ≤ ∫ ω, (∫ s in Set.Icc 0 (t:ℝ), f1 s.toNNReal ω ^ (m + 1)) ∂P :=
      integral_nonneg fun ω => integral_nonneg fun s => pow_nonneg (hf10 _ _) _
    have htm : (t:ℝ) ^ m ≤ (T:ℝ) ^ m := pow_le_pow_left₀ ht0 htR m
    have htr : (t:ℝ) ^ r ≤ (T:ℝ) ^ r := pow_le_pow_left₀ ht0 htR r
    have htm1 : (t:ℝ) ^ (m + 1) ≤ (T:ℝ) ^ (m + 1) := pow_le_pow_left₀ ht0 htR _
    have htr1 : (t:ℝ) ^ (r + 1) ≤ (T:ℝ) ^ (r + 1) := pow_le_pow_left₀ ht0 htR _
    refine hint.trans ?_
    calc 8 ^ m * ((t:ℝ) ^ m * (L ^ (m + 1) * G
            + ∫ ω, (∫ s in Set.Icc 0 (t:ℝ), f1 s.toNNReal ω ^ (m + 1)) ∂P)
            + ε ^ m * ∫ ω, (∫ s in Set.Icc 0 (t:ℝ), f2 s.toNNReal ω ^ (m + 1)) ∂P)
          + 2 ^ m * N ^ m * ∑ i, ∑ j, ∫ ω, |J i j t ω| ^ (m + 1) ∂P
        ≤ 8 ^ m * ((t:ℝ) ^ m * (L ^ (m + 1) * G + t * A1) + ε ^ m * (ε * A2))
          + 2 ^ m * N ^ m * (N * (C1 * ((t:ℝ) ^ r * (3 ^ m * (L ^ (m + 1) * G + t * B1))
          + ε ^ (r + 1) * (3 ^ m * B2)))) := by
          gcongr
      _ = (8 ^ m * (t:ℝ) ^ m * L ^ (m + 1) + W * (t:ℝ) ^ r * 3 ^ m * L ^ (m + 1)) * G
          + (8 ^ m * (t:ℝ) ^ (m + 1) * A1 + 8 ^ m * ε ^ (m + 1) * A2
            + W * 3 ^ m * (t:ℝ) ^ (r + 1) * B1 + W * 3 ^ m * ε ^ (r + 1) * B2) := by
          rw [hW]; ring
      _ ≤ c1 * G + (8 ^ m * (T:ℝ) ^ (m + 1) * Sg + 8 ^ m * Sg
            + W * 3 ^ m * (T:ℝ) ^ (r + 1) * Sg + W * 3 ^ m * Sg) := by
          have hx1 : 0 ≤ ε ^ (m + 1) * A2 := by positivity
          have hy1 : 0 ≤ ε ^ (r + 1) * B2 := by positivity
          have hA1Sg : A1 ≤ Sg := by rw [hSg]; linarith
          have hA2Sg : ε ^ (m + 1) * A2 ≤ Sg := by rw [hSg]; linarith
          have hB1Sg : B1 ≤ Sg := by rw [hSg]; linarith
          have hB2Sg : ε ^ (r + 1) * B2 ≤ Sg := by rw [hSg]; linarith
          refine add_le_add ?_ ?_
          · rw [hc1]; gcongr
          · have e1 : 8 ^ m * (t:ℝ) ^ (m + 1) * A1 ≤ 8 ^ m * (T:ℝ) ^ (m + 1) * Sg := by gcongr
            have e2 : 8 ^ m * ε ^ (m + 1) * A2 ≤ 8 ^ m * Sg := by
              rw [mul_assoc]; gcongr
            have e3 : W * 3 ^ m * (t:ℝ) ^ (r + 1) * B1 ≤ W * 3 ^ m * (T:ℝ) ^ (r + 1) * Sg := by
              gcongr
            have e4 : W * 3 ^ m * ε ^ (r + 1) * B2 ≤ W * 3 ^ m * Sg := by
              rw [mul_assoc (W * 3 ^ m)]; gcongr
            linarith
      _ = Kc * Sg + c1 * G := by rw [hKc]; ring
  intro t ht
  have hgron := gronwall_Icc (g := g) (A := Kc * Sg) (B := c1) (T := T) (M := Sx) hc10
    (fun s _ => hg0 s) (fun s _ => hgM s) hgi (fun s hs => by
      rw [hg_eq s hs]
      have := key s.toNNReal (toNNReal_le_of_mem hs le_rfl)
      rwa [Real.coe_toNNReal s hs.1] at this)
  have h1 := hgron t ⟨NNReal.coe_nonneg t, by exact_mod_cast ht⟩
  rw [hg_eq t ⟨NNReal.coe_nonneg t, by exact_mod_cast ht⟩, Real.toNNReal_coe] at h1
  calc _ ≤ Kc * Sg * Real.exp (c1 * t) := h1
    _ ≤ Kc * Sg * Real.exp (c1 * T) := by
        gcongr
    _ = Kc * Real.exp (c1 * T) * Sg := by ring

end Gm2

section Det

variable {n k : ℕ}

theorem v_lip {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin n → ℝ) → F} (hf : Differentiable ℝ f) {C : ℝ} (hC : ∀ x, ‖fderiv ℝ f x‖ ≤ C)
    (x x' : Fin n → ℝ) : ‖f x - f x'‖ ≤ C * ‖x - x'‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hf z) (fun z _ => hC z) convex_univ
    trivial trivial

theorem line_deriv (x z : Fin n → ℝ) (θ : ℝ) : HasDerivAt (fun θ : ℝ => x + θ • z) z θ := by
  simpa using ((hasDerivAt_id θ).smul_const z).const_add x

theorem taylor1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (Fin n → ℝ) → F}
    (hf : Differentiable ℝ f) (x z : Fin n → ℝ) {ρ : ℝ}
    (hρ : ∀ θ ∈ Set.Icc (0:ℝ) 1, ‖fderiv ℝ f (x + θ • z) - fderiv ℝ f x‖ ≤ ρ) :
    ‖f (x + z) - f x - fderiv ℝ f x z‖ ≤ ρ * ‖z‖ := by
  have hd : ∀ θ, HasDerivAt (fun θ : ℝ => f (x + θ • z) - θ • fderiv ℝ f x z)
      (fderiv ℝ f (x + θ • z) z - fderiv ℝ f x z) θ := by
    intro θ
    have h1 := (hf (x + θ • z)).hasFDerivAt.comp_hasDerivAt θ (line_deriv x z θ)
    have h2 := (hasDerivAt_id θ).smul_const (fderiv ℝ f x z)
    exact (h1.sub h2).congr_deriv (by rw [one_smul])
  have := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun θ : ℝ => f (x + θ • z) - θ • fderiv ℝ f x z) (a := 0) (b := 1) (C := ρ * ‖z‖)
    (fun θ _ => (hd θ).hasDerivWithinAt) (fun θ hθ => by
      rw [← sub_apply]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hρ θ ⟨hθ.1, hθ.2.le⟩) (norm_nonneg _))) 1
    ⟨zero_le_one, le_rfl⟩
  have e : (f (x + (1:ℝ) • z) - (1:ℝ) • fderiv ℝ f x z) - (f (x + (0:ℝ) • z) - (0:ℝ) • fderiv ℝ f x z)
      = f (x + z) - f x - fderiv ℝ f x z := by
    simp only [one_smul, zero_smul, add_zero, sub_zero]; abel
  rw [e, sub_zero, mul_one] at this
  exact this

theorem taylor2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (Fin n → ℝ) → F}
    (hf : ContDiff ℝ 2 f) (x z : Fin n → ℝ) {ρ : ℝ}
    (hρ : ∀ θ ∈ Set.Icc (0:ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ f) (x + θ • z) - fderiv ℝ (fderiv ℝ f) x‖ ≤ ρ) :
    ‖f (x + z) - f x - fderiv ℝ f x z - (1 / 2 : ℝ) • d2 f x z‖ ≤ ρ * ‖z‖ ^ 2 := by
  have hd1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hρ0 : 0 ≤ ρ := by
    have := hρ 0 ⟨le_rfl, zero_le_one⟩
    exact (norm_nonneg (fderiv ℝ (fderiv ℝ f) (x + (0:ℝ) • z) - fderiv ℝ (fderiv ℝ f) x)).trans this
  set D2 := d2 f x z with hD2
  have hd' : ∀ θ, HasDerivAt (fun θ : ℝ => fderiv ℝ f (x + θ • z) z - fderiv ℝ f x z - θ • D2)
      (fderiv ℝ (fderiv ℝ f) (x + θ • z) z z - D2) θ := by
    intro θ
    have h1 := (hd2 (x + θ • z)).hasFDerivAt.comp_hasDerivAt θ (line_deriv x z θ)
    have h2 := h1.clm_apply (hasDerivAt_const θ z)
    have h3 := (h2.sub_const (fderiv ℝ f x z)).sub ((hasDerivAt_id θ).smul_const D2)
    exact h3.congr_deriv (by simp)
  have hb' : ∀ θ ∈ Set.Icc (0:ℝ) 1,
      ‖fderiv ℝ f (x + θ • z) z - fderiv ℝ f x z - θ • D2‖ ≤ ρ * ‖z‖ ^ 2 * θ := by
    intro θ hθ
    have := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun θ : ℝ => fderiv ℝ f (x + θ • z) z - fderiv ℝ f x z - θ • D2) (a := 0) (b := 1)
      (C := ρ * ‖z‖ ^ 2) (fun θ _ => (hd' θ).hasDerivWithinAt) (fun θ hθ => by
        have e : fderiv ℝ (fderiv ℝ f) (x + θ • z) z z - D2 =
            (fderiv ℝ (fderiv ℝ f) (x + θ • z) - fderiv ℝ (fderiv ℝ f) x) z z := by
          simp [hD2, d2]
        rw [e]
        calc _ ≤ ‖fderiv ℝ (fderiv ℝ f) (x + θ • z) - fderiv ℝ (fderiv ℝ f) x‖ * ‖z‖ * ‖z‖ :=
              ContinuousLinearMap.le_opNorm₂ _ _ _
          _ ≤ ρ * ‖z‖ * ‖z‖ := by gcongr; exact hρ θ ⟨hθ.1, hθ.2.le⟩
          _ = ρ * ‖z‖ ^ 2 := by ring) θ hθ
    simpa using this
  have hd : ∀ θ, HasDerivAt
      (fun θ : ℝ => f (x + θ • z) - f x - θ • fderiv ℝ f x z - (θ ^ 2 / 2) • D2)
      (fderiv ℝ f (x + θ • z) z - fderiv ℝ f x z - θ • D2) θ := by
    intro θ
    have h1 := (hd1 (x + θ • z)).hasFDerivAt.comp_hasDerivAt θ (line_deriv x z θ)
    have h2 := ((h1.sub_const (f x)).sub ((hasDerivAt_id θ).smul_const (fderiv ℝ f x z))).sub
      (((hasDerivAt_pow 2 θ).div_const 2).smul_const D2)
    have e2 : ((((2:ℕ):ℝ) * θ ^ (2 - 1)) / 2 : ℝ) = θ := by norm_num
    refine h2.congr_deriv ?_
    rw [e2, one_smul]
  have := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun θ : ℝ => f (x + θ • z) - f x - θ • fderiv ℝ f x z - (θ ^ 2 / 2) • D2)
    (a := 0) (b := 1) (C := ρ * ‖z‖ ^ 2) (fun θ _ => (hd θ).hasDerivWithinAt) (fun θ hθ =>
      (hb' θ ⟨hθ.1, hθ.2.le⟩).trans (by
        have : 0 ≤ ρ * ‖z‖ ^ 2 := by positivity
        nlinarith [hθ.2])) 1 ⟨zero_le_one, le_rfl⟩
  have e : (f (x + (1:ℝ) • z) - f x - (1:ℝ) • fderiv ℝ f x z - ((1:ℝ) ^ 2 / 2) • D2) -
      (f (x + (0:ℝ) • z) - f x - (0:ℝ) • fderiv ℝ f x z - ((0:ℝ) ^ 2 / 2) • D2) =
      f (x + z) - f x - fderiv ℝ f x z - (1 / 2 : ℝ) • D2 := by
    simp only [one_smul, zero_smul, add_zero, sub_self, one_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, sub_zero]
  rw [e, sub_zero, mul_one] at this
  exact this

theorem unif_ball {E : Type*} [NormedAddCommGroup E] {Φ : (Fin n → ℝ) × (Fin k → ℝ) → E}
    (hΦ : Continuous Φ) {η : ℝ} (hη : 0 < η) (R : ℝ) :
    ∃ δ > 0, ∀ x v y, ‖x‖ ≤ R → ‖v‖ ≤ R → ‖y - x‖ ≤ δ → ‖Φ (y, v) - Φ (x, v)‖ ≤ η := by
  have hK : IsCompact (Metric.closedBall (0 : Fin n → ℝ) (R + 1) ×ˢ
      Metric.closedBall (0 : Fin k → ℝ) R) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨δ, hδ, hδΦ⟩ := Metric.uniformContinuousOn_iff_le.1
    (hK.uniformContinuousOn_of_continuous hΦ.continuousOn) η hη
  refine ⟨min δ 1, lt_min hδ one_pos, fun x v y hx hv hy => ?_⟩
  have hmx : (x, v) ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 1) ×ˢ
      Metric.closedBall (0 : Fin k → ℝ) R :=
    ⟨by rw [mem_closedBall_zero_iff]; linarith, by rwa [mem_closedBall_zero_iff]⟩
  have hmy : (y, v) ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 1) ×ˢ
      Metric.closedBall (0 : Fin k → ℝ) R := by
    refine ⟨?_, by rwa [mem_closedBall_zero_iff]⟩
    rw [mem_closedBall_zero_iff]
    calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ 1 + R := add_le_add (hy.trans (min_le_right _ _)) hx
      _ = R + 1 := by ring
  have := hδΦ (y, v) hmy (x, v) hmx (by
    rw [Prod.dist_eq, dist_self, dist_eq_norm]
    exact (max_le (hy.trans (min_le_left _ _)) hδ.le))
  rwa [dist_eq_norm] at this

structure Good (C : ℝ) (F : (Fin k → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) : Prop where
  c2 : ∀ v, ContDiff ℝ 2 (F v)
  cont : Continuous (fun q : (Fin n → ℝ) × (Fin k → ℝ) => F q.2 q.1)
  cont1 : Continuous (fun q : (Fin n → ℝ) × (Fin k → ℝ) => fderiv ℝ (F q.2) q.1)
  cont2 : Continuous (fun q : (Fin n → ℝ) × (Fin k → ℝ) => fderiv ℝ (fderiv ℝ (F q.2)) q.1)
  b1 : ∀ v x, ‖fderiv ℝ (F v) x‖ ≤ C
  b2 : ∀ v x, ‖fderiv ℝ (fderiv ℝ (F v)) x‖ ≤ C
  b0 : ∀ v x, ‖F v x‖ ≤ C * (1 + ‖x‖ + ‖v‖)

theorem jac_mulVec (f : (Fin n → ℝ) → (Fin n → ℝ)) (x w : Fin n → ℝ) :
    jac f x *ᵥ w = fderiv ℝ f x w := by
  ext i
  have hw : w = ∑ j, w j • (Pi.single j (1:ℝ) : Fin n → ℝ) := by
    ext l; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hw]
  simp [Matrix.mulVec, dotProduct, jac, map_sum, map_smul, mul_comm]

namespace Good

variable {C : ℝ} {F : (Fin k → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}

theorem C0 (hF : Good C F) : 0 ≤ C := (norm_nonneg _).trans (hF.b1 0 0)

theorem diff (hF : Good C F) (v : Fin k → ℝ) : Differentiable ℝ (F v) :=
  (hF.c2 v).differentiable (by norm_num)

theorem diff1 (hF : Good C F) (v : Fin k → ℝ) : Differentiable ℝ (fderiv ℝ (F v)) :=
  ((hF.c2 v).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

theorem lip (hF : Good C F) (v : Fin k → ℝ) (x x' : Fin n → ℝ) :
    ‖F v x - F v x'‖ ≤ C * ‖x - x'‖ := v_lip (hF.diff v) (hF.b1 v) x x'

theorem jac_le (hF : Good C F) (v : Fin k → ℝ) (x w : Fin n → ℝ) :
    ‖jac (F v) x *ᵥ w‖ ≤ C * ‖w‖ := by
  rw [jac_mulVec]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hF.b1 v x)
    (norm_nonneg _))

theorem djac_le (hF : Good C F) (v v' : Fin k → ℝ) (x w : Fin n → ℝ) :
    ‖(jac (F v') x - jac (F v) x) *ᵥ w‖ ≤ 2 * C * ‖w‖ := by
  rw [Matrix.sub_mulVec]
  calc _ ≤ ‖jac (F v') x *ᵥ w‖ + ‖jac (F v) x *ᵥ w‖ := norm_sub_le _ _
    _ ≤ C * ‖w‖ + C * ‖w‖ := add_le_add (hF.jac_le _ _ _) (hF.jac_le _ _ _)
    _ = 2 * C * ‖w‖ := by ring

theorem bil_le (hF : Good C F) (v : Fin k → ℝ) (x a b : Fin n → ℝ) :
    ‖fderiv ℝ (fderiv ℝ (F v)) x a b‖ ≤ C * ‖a‖ * ‖b‖ :=
  (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (by
    gcongr; exact hF.b2 v x)

theorem d2_le (hF : Good C F) (v : Fin k → ℝ) (x a : Fin n → ℝ) :
    ‖d2 (F v) x a‖ ≤ C * ‖a‖ ^ 2 := by
  have := hF.bil_le v x a a
  rw [pow_two, ← mul_assoc]; exact this

theorem R1_le (hF : Good C F) (v : Fin k → ℝ) (x z : Fin n → ℝ) :
    ‖F v (x + z) - F v x - fderiv ℝ (F v) x z‖ ≤ C * ‖z‖ ^ 2 := by
  have := taylor1 (hF.diff v) x z (ρ := C * ‖z‖) (fun θ hθ => by
    have h := v_lip (hF.diff1 v) (hF.b2 v) (x + θ • z) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ.1] at h
    calc _ ≤ C * (θ * ‖z‖) := h
      _ ≤ C * (1 * ‖z‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hθ.2 (norm_nonneg _)) hF.C0
      _ = C * ‖z‖ := by ring)
  calc _ ≤ C * ‖z‖ * ‖z‖ := this
    _ = C * ‖z‖ ^ 2 := by ring

theorem R2_le (hF : Good C F) (v : Fin k → ℝ) (x z : Fin n → ℝ) :
    ‖F v (x + z) - F v x - fderiv ℝ (F v) x z - (1 / 2 : ℝ) • d2 (F v) x z‖ ≤ 2 * C * ‖z‖ ^ 2 :=
  taylor2 (hF.c2 v) x z (fun θ _ => (norm_sub_le (fderiv ℝ (fderiv ℝ (F v)) (x + θ • z))
    (fderiv ℝ (fderiv ℝ (F v)) x)).trans
    ((add_le_add (hF.b2 v _) (hF.b2 v x)).trans (le_of_eq (two_mul C).symm)))

theorem R2_trunc (hF : Good C F) {η : ℝ} (hη : 0 < η) {R : ℝ} (hR : 0 < R) :
    ∃ δ > 0, ∀ v x z,
      ‖F v (x + z) - F v x - fderiv ℝ (F v) x z - (1 / 2 : ℝ) • d2 (F v) x z‖ ≤
        η * ‖z‖ ^ 2 + 2 * C * ‖z‖ ^ 2 * ((‖x‖ ^ 2 + ‖v‖ ^ 2) / R ^ 2)
          + 2 * C * ‖z‖ ^ 4 / δ ^ 2 := by
  obtain ⟨δ, hδ, hδΦ⟩ := unif_ball (E := (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (Φ := fun q : (Fin n → ℝ) × (Fin k → ℝ) => fderiv ℝ (fderiv ℝ (F q.2)) q.1) hF.cont2 hη R
  refine ⟨δ, hδ, fun v x z => ?_⟩
  have hC := hF.C0
  have h1 : 0 ≤ 2 * C * ‖z‖ ^ 2 * ((‖x‖ ^ 2 + ‖v‖ ^ 2) / R ^ 2) := by positivity
  have h2 : 0 ≤ 2 * C * ‖z‖ ^ 4 / δ ^ 2 := by positivity
  have h3 : 0 ≤ η * ‖z‖ ^ 2 := by positivity
  by_cases hx : ‖x‖ ≤ R
  · by_cases hv : ‖v‖ ≤ R
    · by_cases hz : ‖z‖ ≤ δ
      · have := taylor2 (hF.c2 v) x z (ρ := η) (fun θ hθ => by
          have := hδΦ x v (x + θ • z) hx hv (by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ.1]
            calc θ * ‖z‖ ≤ 1 * δ := mul_le_mul hθ.2 hz (norm_nonneg _) zero_le_one
              _ = δ := one_mul _)
          exact this)
        linarith
      · push Not at hz
        have hz2 : δ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hδ.le hz.le 2
        have : 2 * C * ‖z‖ ^ 2 ≤ 2 * C * ‖z‖ ^ 4 / δ ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          have : ‖z‖ ^ 4 = ‖z‖ ^ 2 * ‖z‖ ^ 2 := by ring
          rw [this]
          have : 0 ≤ 2 * C * ‖z‖ ^ 2 := by positivity
          nlinarith
        linarith [hF.R2_le v x z]
    · push Not at hv
      have : 2 * C * ‖z‖ ^ 2 ≤ 2 * C * ‖z‖ ^ 2 * ((‖x‖ ^ 2 + ‖v‖ ^ 2) / R ^ 2) := by
        have : 1 ≤ (‖x‖ ^ 2 + ‖v‖ ^ 2) / R ^ 2 := by
          rw [le_div_iff₀ (by positivity), one_mul]
          nlinarith [pow_le_pow_left₀ hR.le hv.le 2, sq_nonneg ‖x‖]
        have : 0 ≤ 2 * C * ‖z‖ ^ 2 := by positivity
        nlinarith
      linarith [hF.R2_le v x z]
  · push Not at hx
    have : 2 * C * ‖z‖ ^ 2 ≤ 2 * C * ‖z‖ ^ 2 * ((‖x‖ ^ 2 + ‖v‖ ^ 2) / R ^ 2) := by
      have : 1 ≤ (‖x‖ ^ 2 + ‖v‖ ^ 2) / R ^ 2 := by
        rw [le_div_iff₀ (by positivity), one_mul]
        nlinarith [pow_le_pow_left₀ hR.le hx.le 2, sq_nonneg ‖v‖]
      have : 0 ≤ 2 * C * ‖z‖ ^ 2 := by positivity
      nlinarith
    linarith [hF.R2_le v x z]

end Good

end Det

section Pointwise

variable {n k : ℕ} {C : ℝ} {F : (Fin k → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}

namespace Good

theorem dF_le (hF : Good C F) (v ve : Fin k → ℝ) (x : Fin n → ℝ) :
    ‖F ve x - F v x‖ ≤ C * (2 + 2 * ‖x‖ + ‖ve‖ + ‖v‖) := by
  calc _ ≤ ‖F ve x‖ + ‖F v x‖ := norm_sub_le _ _
    _ ≤ C * (1 + ‖x‖ + ‖ve‖) + C * (1 + ‖x‖ + ‖v‖) := add_le_add (hF.b0 _ _) (hF.b0 _ _)
    _ = _ := by ring

theorem az_le (hF : Good C F) (v ve : Fin k → ℝ) (x xe : Fin n → ℝ) :
    ‖F ve xe - F v x‖ ≤ C * ‖xe - x‖ + ‖F ve x - F v x‖ := by
  calc _ = ‖(F ve xe - F ve x) + (F ve x - F v x)‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hF.lip _ _ _) le_rfl)

theorem a1_le (hF : Good C F) (v ve : Fin k → ℝ) (x y1 : Fin n → ℝ) :
    ‖jac (F v) x *ᵥ y1 + (F ve x - F v x)‖ ≤ C * ‖y1‖ + ‖F ve x - F v x‖ :=
  (norm_add_le _ _).trans (add_le_add (hF.jac_le _ _ _) le_rfl)

theorem aw_le (hF : Good C F) (v ve : Fin k → ℝ) (x xe y1 : Fin n → ℝ) :
    ‖(F ve xe - F v x) - (jac (F v) x *ᵥ y1 + (F ve x - F v x))‖ ≤
      C * ‖(xe - x) - y1‖ + C * ‖xe - x‖ ^ 2 + ‖(jac (F ve) x - jac (F v) x) *ᵥ (xe - x)‖ := by
  have key : (F ve xe - F v x) - (jac (F v) x *ᵥ y1 + (F ve x - F v x)) =
      (F ve (x + (xe - x)) - F ve x - fderiv ℝ (F ve) x (xe - x))
        + (jac (F ve) x - jac (F v) x) *ᵥ (xe - x) + jac (F v) x *ᵥ ((xe - x) - y1) := by
    simp only [Matrix.sub_mulVec, jac_mulVec, add_sub_cancel, map_sub]
    abel
  rw [key]
  calc _ ≤ ‖F ve (x + (xe - x)) - F ve x - fderiv ℝ (F ve) x (xe - x)‖
        + ‖(jac (F ve) x - jac (F v) x) *ᵥ (xe - x)‖ + ‖jac (F v) x *ᵥ ((xe - x) - y1)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C * ‖xe - x‖ ^ 2 + ‖(jac (F ve) x - jac (F v) x) *ᵥ (xe - x)‖
        + C * ‖(xe - x) - y1‖ :=
        add_le_add (add_le_add (hF.R1_le _ _ _) le_rfl) (hF.jac_le _ _ _)
    _ = _ := by ring

theorem a2_le (hF : Good C F) (v ve : Fin k → ℝ) (x y1 y2 : Fin n → ℝ) :
    ‖jac (F v) x *ᵥ y2 + (1 / 2 : ℝ) • d2 (F v) x y1 + (jac (F ve) x - jac (F v) x) *ᵥ y1‖ ≤
      C * ‖y2‖ + C * ‖y1‖ ^ 2 + ‖(jac (F ve) x - jac (F v) x) *ᵥ y1‖ := by
  have hC := hF.C0
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (hF.jac_le _ _ _) ?_)) le_rfl)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have := hF.d2_le v x y1
  have : 0 ≤ C * ‖y1‖ ^ 2 := by positivity
  nlinarith

theorem ar_le (hF : Good C F) (v ve : Fin k → ℝ) (x xe y1 y2 : Fin n → ℝ) :
    ‖(F ve xe - F v x) - (jac (F v) x *ᵥ y1 + (F ve x - F v x))
        - (jac (F v) x *ᵥ y2 + (1 / 2 : ℝ) • d2 (F v) x y1
          + (jac (F ve) x - jac (F v) x) *ᵥ y1)‖ ≤
      C * ‖(xe - x) - y1 - y2‖
        + (‖F ve xe - F ve x - fderiv ℝ (F ve) x (xe - x) - (1 / 2 : ℝ) • d2 (F ve) x (xe - x)‖
          + C * ‖(xe - x) - y1‖ * (‖xe - x‖ + ‖y1‖))
        + (‖(jac (F ve) x - jac (F v) x) *ᵥ ((xe - x) - y1)‖
          + ‖d2 (F ve) x (xe - x) - d2 (F v) x (xe - x)‖) := by
  have hC := hF.C0
  set z := xe - x with hz
  set B := fderiv ℝ (fderiv ℝ (F v)) x with hB
  set R2e := F ve xe - F ve x - fderiv ℝ (F ve) x z - (1 / 2 : ℝ) • d2 (F ve) x z with hR2e
  have key : (F ve xe - F v x) - (jac (F v) x *ᵥ y1 + (F ve x - F v x))
        - (jac (F v) x *ᵥ y2 + (1 / 2 : ℝ) • d2 (F v) x y1
          + (jac (F ve) x - jac (F v) x) *ᵥ y1) =
      R2e + jac (F v) x *ᵥ (z - y1 - y2) + (jac (F ve) x - jac (F v) x) *ᵥ (z - y1)
        + (1 / 2 : ℝ) • (d2 (F ve) x z - d2 (F v) x z)
        + (1 / 2 : ℝ) • (B (z - y1) z + B y1 (z - y1)) := by
    simp only [hR2e, Matrix.sub_mulVec, jac_mulVec, d2, map_sub, sub_apply,
      smul_sub, smul_add, hB]
    abel
  rw [key]
  have hT4 : ‖B (z - y1) z + B y1 (z - y1)‖ ≤ C * ‖z - y1‖ * (‖z‖ + ‖y1‖) := by
    calc _ ≤ ‖B (z - y1) z‖ + ‖B y1 (z - y1)‖ := norm_add_le _ _
      _ ≤ C * ‖z - y1‖ * ‖z‖ + C * ‖y1‖ * ‖z - y1‖ :=
          add_le_add (hF.bil_le _ _ _ _) (hF.bil_le _ _ _ _)
      _ = _ := by ring
  have hhalf : ∀ w : Fin n → ℝ, ‖(1 / 2 : ℝ) • w‖ ≤ ‖w‖ := fun w => by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have := norm_nonneg w; linarith
  calc _ ≤ ‖R2e‖ + ‖jac (F v) x *ᵥ (z - y1 - y2)‖ + ‖(jac (F ve) x - jac (F v) x) *ᵥ (z - y1)‖
        + ‖(1 / 2 : ℝ) • (d2 (F ve) x z - d2 (F v) x z)‖
        + ‖(1 / 2 : ℝ) • (B (z - y1) z + B y1 (z - y1))‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact norm_add_le _ _
    _ ≤ ‖R2e‖ + C * ‖z - y1 - y2‖ + ‖(jac (F ve) x - jac (F v) x) *ᵥ (z - y1)‖
        + ‖d2 (F ve) x z - d2 (F v) x z‖ + C * ‖z - y1‖ * (‖z‖ + ‖y1‖) := by
        gcongr
        · exact hF.jac_le _ _ _
        · exact hhalf _
        · exact (hhalf _).trans hT4
    _ = _ := by ring

end Good

end Pointwise

section Infra

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ}

private theorem var_itoAdd (hB : IsStdBrownian P B) {T j H H' J J'} (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J) (hJ' : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H' J') : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) (fun s ω => H s ω + H' s ω) (fun t ω => J t ω + J' t ω) := ito_add_B hB hJ hJ'

theorem v_add_pow_le (a b : ℝ≥0∞) (m : ℕ) : (a + b) ^ m ≤ 2 ^ m * (a ^ m + b ^ m) := by
  have h1 : a + b ≤ 2 * max a b := by
    rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  calc (a + b) ^ m ≤ (2 * max a b) ^ m := pow_le_pow_left' h1 m
    _ = 2 ^ m * (max a b) ^ m := mul_pow _ _ _
    _ ≤ 2 ^ m * (a ^ m + b ^ m) := by
      gcongr
      rcases le_total a b with h | h
      · rw [max_eq_right h]; exact le_add_self
      · rw [max_eq_left h]; exact le_self_add

theorem momBdd_le2 {E E1 E2 : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E1]
    [NormedAddCommGroup E2] {T : ℝ≥0} {m : ℕ} {f : ℝ≥0 → Ω → E} {g1 : ℝ≥0 → Ω → E1}
    {g2 : ℝ≥0 → Ω → E2} (hg1 : ∀ t, AEStronglyMeasurable (g1 t) P)
    (h1 : MomBdd P T m g1) (h2 : MomBdd P T m g2)
    (hf : ∀ t ω, ‖f t ω‖ ≤ ‖g1 t ω‖ + ‖g2 t ω‖) : MomBdd P T m f := by
  unfold MomBdd at *
  refine lt_of_le_of_lt (b := 2 ^ m * ((⨆ t ≤ T, ∫⁻ ω, ‖g1 t ω‖ₑ ^ m ∂P)
      + ⨆ t ≤ T, ∫⁻ ω, ‖g2 t ω‖ₑ ^ m ∂P)) (iSup₂_le fun t ht => ?_)
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num)) (ENNReal.add_lt_top.2 ⟨h1, h2⟩))
  calc ∫⁻ ω, ‖f t ω‖ₑ ^ m ∂P ≤ ∫⁻ ω, 2 ^ m * (‖g1 t ω‖ₑ ^ m + ‖g2 t ω‖ₑ ^ m) ∂P := by
        refine lintegral_mono fun ω => ?_
        refine le_trans (pow_le_pow_left' ?_ m) (v_add_pow_le _ _ m)
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hf t ω)
    _ = 2 ^ m * (∫⁻ ω, ‖g1 t ω‖ₑ ^ m ∂P + ∫⁻ ω, ‖g2 t ω‖ₑ ^ m ∂P) := by
        rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (by norm_num)),
          lintegral_add_left' ((hg1 t).enorm.pow_const m)]
    _ ≤ _ := by
        gcongr
        · exact le_iSup₂ (f := fun t (_ : t ≤ T) => ∫⁻ ω, ‖g1 t ω‖ₑ ^ m ∂P) t ht
        · exact le_iSup₂ (f := fun t (_ : t ≤ T) => ∫⁻ ω, ‖g2 t ω‖ₑ ^ m ∂P) t ht

theorem momBdd_const {E : Type*} [NormedAddCommGroup E] (T : ℝ≥0) (m : ℕ) (c : E) :
    MomBdd P T m (fun _ _ => c) := by
  unfold MomBdd
  refine lt_of_le_of_lt (iSup₂_le fun t _ => le_of_eq rfl) ?_
  simp [lintegral_const]

theorem prog_meas {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {x : ℝ≥0 → Ω → E} (hx : IsStronglyProgressive 𝓕 x) (t : ℝ≥0) :
    AEStronglyMeasurable (x t) P :=
  ((hx.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable

theorem allMom_sub {ι : Type*} [Fintype ι] {𝓕 : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {x x' : ℝ≥0 → Ω → ι → ℝ} (hx : IsStronglyProgressive 𝓕 x) (h1 : AllMom P T x)
    (h2 : AllMom P T x') : AllMom P T (fun s ω => x s ω - x' s ω) :=
  fun m => momBdd_le2 (prog_meas hx) (h1 m) (h2 m) (fun t ω => norm_sub_le _ _)

theorem itoProc_sub (hB : IsStdBrownian P B) {ι : Type*} [Fintype ι] {T : ℝ≥0}
    {ξ ξ' : ι → ℝ} {a a' : ℝ≥0 → Ω → ι → ℝ} {c c' : Fin d → ℝ≥0 → Ω → ι → ℝ}
    {x x' : ℝ≥0 → Ω → ι → ℝ}
    (hx : IsItoProcess (brownianFiltration hB) P T B ξ a c x)
    (hx' : IsItoProcess (brownianFiltration hB) P T B ξ' a' c' x') :
    IsItoProcess (brownianFiltration hB) P T B (ξ - ξ') (fun s ω => a s ω - a' s ω)
      (fun j s ω => c j s ω - c' j s ω) (fun s ω => x s ω - x' s ω) := by
  obtain ⟨hxp, hx2, J, hJ, hrep⟩ := hx
  obtain ⟨hxp', hx2', J', hJ', hrep'⟩ := hx'
  refine ⟨fun i => (hxp i).sub (hxp' i), ?_, fun i j t ω => J i j t ω - J' i j t ω, ?_, ?_⟩
  · exact momBdd_le2 (m := 2) (prog_meas hxp) hx2 hx2' (fun t ω => norm_sub_le _ _)
  · intro i j
    have h1 := var_itoAdd hB (hJ i j) (ito_smul (hJ' i j) (-1))
    have e1 : (fun s ω => c j s ω i + -1 * c' j s ω i) = (fun s ω => (c j s ω - c' j s ω) i) := by
      funext s ω; simp; ring
    have e2 : (fun t ω => J i j t ω + -1 * J' i j t ω) = (fun t ω => J i j t ω - J' i j t ω) := by
      funext t ω; ring
    rw [e1, e2] at h1
    exact h1
  · intro t ht
    filter_upwards [hrep t ht, hrep' t ht] with ω h h'
    refine ⟨h.1.sub h'.1, fun i => ?_⟩
    rw [integral_sub h.1 h'.1]
    simp only [Pi.sub_apply, h.2 i, h'.2 i, Finset.sum_sub_distrib]
    ring

theorem v_growth_allLmF {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {𝓕 : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {w : ℝ≥0 → Ω → F} {f : ℝ≥0 → Ω → E}
    (hf : IsStronglyProgressive 𝓕 f) (hw : ∀ m : ℕ, MomBdd P T m w) (C : ℝ)
    (hC0 : 0 ≤ C) (hfw : ∀ s ω, ‖f s ω‖ ≤ C * (1 + ‖w s ω‖)) : AllLmF 𝓕 P T f := by
  intro m
  refine ⟨hf, ?_⟩
  have hS := hw m
  set S := ⨆ t ≤ T, ∫⁻ ω, ‖w t ω‖ₑ ^ m ∂P
  refine lt_of_le_of_lt (v_prog_lintegral_le hf T P m (ENNReal.ofReal C ^ m * 2 ^ m * (1 + S)) ?_)
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (by simp))
      (ENNReal.add_lt_top.2 ⟨by simp, hS⟩)) ENNReal.ofReal_lt_top)
  intro t ht
  have hpt : ∀ ω, ‖f t ω‖ₑ ^ m ≤ ENNReal.ofReal C ^ m * 2 ^ m * (1 + ‖w t ω‖ₑ ^ m) := by
    intro ω
    have h1 : ‖f t ω‖ₑ ≤ ENNReal.ofReal C * (1 + ‖w t ω‖ₑ) := by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (norm_nonneg _), ← ENNReal.ofReal_mul hC0]
      exact ENNReal.ofReal_le_ofReal (hfw t ω)
    calc ‖f t ω‖ₑ ^ m ≤ (ENNReal.ofReal C * (1 + ‖w t ω‖ₑ)) ^ m := pow_le_pow_left' h1 m
      _ = ENNReal.ofReal C ^ m * (1 + ‖w t ω‖ₑ) ^ m := mul_pow _ _ _
      _ ≤ ENNReal.ofReal C ^ m * (2 ^ m * (1 ^ m + ‖w t ω‖ₑ ^ m)) := by
        gcongr; exact v_add_pow_le _ _ _
      _ = _ := by rw [one_pow, mul_assoc]
  calc ∫⁻ ω, ‖f t ω‖ₑ ^ m ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal C ^ m * 2 ^ m * (1 + ‖w t ω‖ₑ ^ m) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal C ^ m * 2 ^ m * (1 + ∫⁻ ω, ‖w t ω‖ₑ ^ m ∂P) := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.pow_ne_top (by simp))), lintegral_add_left measurable_const]
      simp
    _ ≤ ENNReal.ofReal C ^ m * 2 ^ m * (1 + S) := by
      gcongr
      exact le_iSup₂ (f := fun t (_ : t ≤ T) => ∫⁻ ω, ‖w t ω‖ₑ ^ m ∂P) t ht

theorem int_bound {f G : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hfm : AEStronglyMeasurable f P)
    (hfG : ∀ ω, f ω ≤ G ω) {p : ℕ} (hG : Integrable (fun ω => G ω ^ p) P) {A : ℝ}
    (hA : ∫ ω, G ω ^ p ∂P ≤ A) :
    Integrable (fun ω => f ω ^ p) P ∧ ∫ ω, f ω ^ p ∂P ≤ A := by
  have hb : ∀ ω, f ω ^ p ≤ G ω ^ p := fun ω => pow_le_pow_left₀ (hf0 ω) (hfG ω) p
  have hi : Integrable (fun ω => f ω ^ p) P :=
    Integrable.mono' hG (hfm.pow p) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (pow_nonneg (hf0 ω) p)]; exact hb ω)
  exact ⟨hi, (integral_mono hi hG hb).trans hA⟩

end Infra

section Stages

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {n k : ℕ}

theorem prog_comp {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {𝓕 : Filtration ℝ≥0 mΩ} {Φ : E → F} (hΦ : Continuous Φ) {X : ℝ≥0 → Ω → E}
    (hX : IsStronglyProgressive 𝓕 X) : IsStronglyProgressive 𝓕 (fun s ω => Φ (X s ω)) :=
  fun i => hΦ.comp_stronglyMeasurable (hX i)

theorem prog_pair {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E} {Y : ℝ≥0 → Ω → F}
    (hX : IsStronglyProgressive 𝓕 X) (hY : IsStronglyProgressive 𝓕 Y) :
    IsStronglyProgressive 𝓕 (fun s ω => (X s ω, Y s ω)) :=
  fun i => (hX i).prodMk (hY i)

theorem prog_const' {E : Type*} [TopologicalSpace E] {𝓕 : Filtration ℝ≥0 mΩ} (c : E) :
    IsStronglyProgressive 𝓕 (fun (_ : ℝ≥0) (_ : Ω) => c) :=
  fun _ => stronglyMeasurable_const

theorem mom_lin3 {f X1 X2 : Ω → ℝ} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (m : ℕ)
    (hf0 : ∀ ω, 0 ≤ f ω) (hfm : AEStronglyMeasurable f P) (hX1 : ∀ ω, 0 ≤ X1 ω)
    (hX2 : ∀ ω, 0 ≤ X2 ω) (hf : ∀ ω, f ω ≤ a + b * X1 ω + c * X2 ω)
    (i1 : Integrable (fun ω => X1 ω ^ (m + 1)) P) (i2 : Integrable (fun ω => X2 ω ^ (m + 1)) P)
    {S1 S2 : ℝ} (hS1 : ∫ ω, X1 ω ^ (m + 1) ∂P ≤ S1) (hS2 : ∫ ω, X2 ω ^ (m + 1) ∂P ≤ S2) :
    Integrable (fun ω => f ω ^ (m + 1)) P ∧
      ∫ ω, f ω ^ (m + 1) ∂P ≤ 3 ^ m * (a ^ (m + 1) + b ^ (m + 1) * S1 + c ^ (m + 1) * S2) := by
  have hG : ∀ ω, f ω ^ (m + 1) ≤
      3 ^ m * (a ^ (m + 1) + b ^ (m + 1) * X1 ω ^ (m + 1) + c ^ (m + 1) * X2 ω ^ (m + 1)) := by
    intro ω
    calc f ω ^ (m + 1) ≤ (a + b * X1 ω + c * X2 ω) ^ (m + 1) :=
          pow_le_pow_left₀ (hf0 ω) (hf ω) _
      _ ≤ 3 ^ m * (a ^ (m + 1) + (b * X1 ω) ^ (m + 1) + (c * X2 ω) ^ (m + 1)) :=
          pow_add3_le ha (mul_nonneg hb (hX1 ω)) (mul_nonneg hc (hX2 ω)) m
      _ = _ := by rw [mul_pow, mul_pow]
  have i12 : Integrable (fun ω => a ^ (m + 1) + b ^ (m + 1) * X1 ω ^ (m + 1)) P :=
    (integrable_const _).add (i1.const_mul _)
  have i123 : Integrable (fun ω => a ^ (m + 1) + b ^ (m + 1) * X1 ω ^ (m + 1)
      + c ^ (m + 1) * X2 ω ^ (m + 1)) P := i12.add (i2.const_mul _)
  have iG : Integrable (fun ω => 3 ^ m * (a ^ (m + 1) + b ^ (m + 1) * X1 ω ^ (m + 1)
      + c ^ (m + 1) * X2 ω ^ (m + 1))) P := i123.const_mul _
  have hfi : Integrable (fun ω => f ω ^ (m + 1)) P :=
    Integrable.mono' iG (hfm.pow _) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (pow_nonneg (hf0 ω) _)]; exact hG ω)
  refine ⟨hfi, (integral_mono hfi iG hG).trans ?_⟩
  have hc' : ∫ _ : Ω, a ^ (m + 1) ∂P = a ^ (m + 1) := by simp
  rw [integral_const_mul, integral_add i12 (i2.const_mul _),
    integral_add (integrable_const _) (i1.const_mul _), integral_const_mul, integral_const_mul, hc']
  gcongr

theorem dF_prog {C : ℝ} {H : (Fin k → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hH : Good C H)
    {𝓕 : Filtration ℝ≥0 mΩ} {y : ℝ≥0 → Ω → Fin n → ℝ} {u ue : ℝ≥0 → Ω → Fin k → ℝ}
    (hy : IsStronglyProgressive 𝓕 y) (hu : IsStronglyProgressive 𝓕 u)
    (hue : IsStronglyProgressive 𝓕 ue) :
    IsStronglyProgressive 𝓕 (fun s ω => H (ue s ω) (y s ω) - H (u s ω) (y s ω)) := by
  have h1 : Continuous (fun q : (Fin n → ℝ) × (Fin k → ℝ) × (Fin k → ℝ) => H q.2.2 q.1) :=
    hH.cont.comp (by fun_prop : Continuous fun q : (Fin n → ℝ) × (Fin k → ℝ) × (Fin k → ℝ) =>
      (q.1, q.2.2))
  have h2 : Continuous (fun q : (Fin n → ℝ) × (Fin k → ℝ) × (Fin k → ℝ) => H q.2.1 q.1) :=
    hH.cont.comp (by fun_prop : Continuous fun q : (Fin n → ℝ) × (Fin k → ℝ) × (Fin k → ℝ) =>
      (q.1, q.2.1))
  exact prog_comp (h1.sub h2) (prog_pair hy (prog_pair hu hue))

theorem stage1 (hB : IsStdBrownian P B) {C : ℝ} {F : (Fin k → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {G : Fin d → (Fin k → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hF : Good C F)
    (hG : ∀ j, Good C (G j)) {T : ℝ≥0} {y : ℝ≥0 → Ω → Fin n → ℝ} {u : ℝ≥0 → Ω → Fin k → ℝ}
    (hy : IsStronglyProgressive (brownianFiltration hB) y)
    (hu : IsStronglyProgressive (brownianFiltration hB) u)
    (hym : AllMom P T y) (hum : AllMom P T u) (v0 : Fin k → ℝ) (q : ℕ) (hq : 1 ≤ q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (τ : ℝ≥0) (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∀ (ue : ℝ≥0 → Ω → Fin k → ℝ) (X a : ℝ≥0 → Ω → Fin n → ℝ)
        (c : Fin d → ℝ≥0 → Ω → Fin n → ℝ),
      IsStronglyProgressive (brownianFiltration hB) ue →
      (∀ s ω, ‖ue s ω‖ ≤ ‖v0‖ + ‖u s ω‖) →
      (∀ s ω, ¬ (τ ≤ s ∧ (s : ℝ) ≤ τ + ε) → ue s ω = u s ω) →
      IsItoProcess (brownianFiltration hB) P T B 0 a c X → AllMom P T X →
      (∀ s ω, ‖a s ω‖ ≤ C * ‖X s ω‖ + ‖F (ue s ω) (y s ω) - F (u s ω) (y s ω)‖) →
      (∀ j s ω, ‖c j s ω‖ ≤ C * ‖X s ω‖ + ‖G j (ue s ω) (y s ω) - G j (u s ω) (y s ω)‖) →
      ∀ t ≤ T, ∫ ω, ‖X t ω‖ ^ (2 * q) ∂P ≤ K * ε ^ q := by
  have hC := hF.C0
  obtain ⟨K, hK0, hK⟩ := gm (ι := Fin n) hB T C hC q hq
  obtain ⟨m, hm⟩ : ∃ m, 2 * q = m + 1 := ⟨2 * q - 1, by omega⟩
  obtain ⟨Sy, hSy0, hSy⟩ := momBdd_bound hy (hym (m + 1))
  obtain ⟨Su, hSu0, hSu⟩ := momBdd_bound hu (hum (m + 1))
  set A : ℝ := 3 ^ m * ((C * (2 + ‖v0‖)) ^ (m + 1) + (2 * C) ^ (m + 1) * Sy
    + (2 * C) ^ (m + 1) * Su) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨K * (2 * A), by positivity, fun τ ε hε hε1 ue X a c hue hueb hueoff hX hXm ha hc t ht => ?_⟩
  have hdF : ∀ (H : (Fin k → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)), Good C H → ∀ s ω,
      ‖H (ue s ω) (y s ω) - H (u s ω) (y s ω)‖ ≤
        C * (2 + ‖v0‖) + 2 * C * ‖y s ω‖ + 2 * C * ‖u s ω‖ := by
    intro H hH s ω
    refine (hH.dF_le _ _ _).trans ?_
    have := mul_le_mul_of_nonneg_left (hueb s ω) hC
    nlinarith
  have hmom : ∀ (H : (Fin k → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)), Good C H → ∀ s ≤ T,
      Integrable (fun ω => ‖H (ue s ω) (y s ω) - H (u s ω) (y s ω)‖ ^ (2 * q)) P ∧
        ∫ ω, ‖H (ue s ω) (y s ω) - H (u s ω) (y s ω)‖ ^ (2 * q) ∂P ≤ A := by
    intro H hH s hs
    rw [hm]
    exact mom_lin3 (by positivity) (by positivity) (by positivity) m (fun ω => norm_nonneg _)
      (prog_meas (dF_prog hH hy hu hue).norm s) (fun ω => norm_nonneg _) (fun ω => norm_nonneg _)
      (hdF H hH s) (hSy s hs).1 (hSu s hs).1 (hSy s hs).2 (hSu s hs).2
  have hspike : ∀ (H : (Fin k → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) s ω,
      ¬ (τ ≤ s ∧ (s : ℝ) ≤ τ + ε) → ‖H (ue s ω) (y s ω) - H (u s ω) (y s ω)‖ = 0 := by
    intro H s ω hs
    rw [hueoff s ω hs, sub_self, norm_zero]
  have hzero : ∀ s ≤ T, Integrable (fun ω => (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) s ω ^ (2 * q)) P ∧
      ∫ ω, (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) s ω ^ (2 * q) ∂P ≤ 0 := fun s _ => by
    refine ⟨integrable_const _, ?_⟩
    simp [zero_pow (by omega : 2 * q ≠ 0)]
  have h := hK τ ε hε X a c (fun _ _ => 0)
    (fun s ω => ‖F (ue s ω) (y s ω) - F (u s ω) (y s ω)‖) (fun _ _ _ => 0)
    (fun j s ω => ‖G j (ue s ω) (y s ω) - G j (u s ω) (y s ω)‖) 0 A 0 A hX (hXm (2 * q))
    (prog_const' 0) (dF_prog hF hy hu hue).norm (fun _ => prog_const' 0)
    (fun j => (dF_prog (hG j) hy hu hue).norm) (fun _ _ => le_rfl) (fun _ _ => norm_nonneg _)
    (fun _ _ _ => le_rfl) (fun _ _ _ => norm_nonneg _) (fun s ω hs => hspike F s ω hs)
    (fun j s ω hs => hspike (G j) s ω hs) (fun s ω => by simpa using ha s ω)
    (fun j s ω => by simpa using hc j s ω) le_rfl hA0 le_rfl hA0 hzero (hmom F hF)
    (fun _ => hzero) (fun j => hmom (G j) (hG j)) t ht
  refine h.trans ?_
  have hεq : ε ^ (2 * q) ≤ ε ^ q := pow_le_pow_of_le_one hε.le hε1 (by omega)
  have hεq0 : 0 ≤ ε ^ q := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hεq hA0]

end Stages

section Stages2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {n k : ℕ}

namespace Good

variable {C : ℝ} {F : (Fin k → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}

theorem cont_d1 (hF : Good C F) :
    Continuous (fun p : ((Fin n → ℝ) × (Fin k → ℝ)) × (Fin n → ℝ) => fderiv ℝ (F p.1.2) p.1.1 p.2) :=
  (hF.cont1.comp continuous_fst).clm_apply continuous_snd

theorem cont_d2 (hF : Good C F) :
    Continuous (fun p : ((Fin n → ℝ) × (Fin k → ℝ)) × (Fin n → ℝ) =>
      d2 (F p.1.2) p.1.1 p.2) :=
  ((hF.cont2.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd

end Good

theorem djac_eq {C : ℝ} {H : (Fin k → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (v ve : Fin k → ℝ)
    (x w : Fin n → ℝ) :
    (jac (H ve) x - jac (H v) x) *ᵥ w = fderiv ℝ (H ve) x w - fderiv ℝ (H v) x w := by
  rw [Matrix.sub_mulVec, jac_mulVec, jac_mulVec]

theorem djac_prog {C : ℝ} {H : (Fin k → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hH : Good C H)
    {𝓕 : Filtration ℝ≥0 mΩ} {y Z : ℝ≥0 → Ω → Fin n → ℝ} {u ue : ℝ≥0 → Ω → Fin k → ℝ}
    (hy : IsStronglyProgressive 𝓕 y) (hu : IsStronglyProgressive 𝓕 u)
    (hue : IsStronglyProgressive 𝓕 ue) (hZ : IsStronglyProgressive 𝓕 Z) :
    IsStronglyProgressive 𝓕
      (fun s ω => (jac (H (ue s ω)) (y s ω) - jac (H (u s ω)) (y s ω)) *ᵥ Z s ω) := by
  have e : (fun s ω => (jac (H (ue s ω)) (y s ω) - jac (H (u s ω)) (y s ω)) *ᵥ Z s ω) =
      fun s ω => fderiv ℝ (H (ue s ω)) (y s ω) (Z s ω) - fderiv ℝ (H (u s ω)) (y s ω) (Z s ω) := by
    funext s ω; exact djac_eq (C := C) _ _ _ _
  rw [e]
  have h1 : Continuous (fun q : (Fin n → ℝ) × (Fin k → ℝ) × (Fin k → ℝ) × (Fin n → ℝ) =>
      fderiv ℝ (H q.2.2.1) q.1 q.2.2.2) :=
    hH.cont_d1.comp (by fun_prop : Continuous fun q : (Fin n → ℝ) × (Fin k → ℝ) × (Fin k → ℝ) ×
      (Fin n → ℝ) => ((q.1, q.2.2.1), q.2.2.2))
  have h2 : Continuous (fun q : (Fin n → ℝ) × (Fin k → ℝ) × (Fin k → ℝ) × (Fin n → ℝ) =>
      fderiv ℝ (H q.2.1) q.1 q.2.2.2) :=
    hH.cont_d1.comp (by fun_prop : Continuous fun q : (Fin n → ℝ) × (Fin k → ℝ) × (Fin k → ℝ) ×
      (Fin n → ℝ) => ((q.1, q.2.1), q.2.2.2))
  exact prog_comp (h1.sub h2) (prog_pair hy (prog_pair hu (prog_pair hue hZ)))

theorem sq_prog {𝓕 : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → Fin n → ℝ}
    (hZ : IsStronglyProgressive 𝓕 Z) (C : ℝ) :
    IsStronglyProgressive 𝓕 (fun s ω => C * ‖Z s ω‖ ^ 2) :=
  prog_comp (by fun_prop : Continuous fun z : Fin n → ℝ => C * ‖z‖ ^ 2) hZ

theorem stage2 (hB : IsStdBrownian P B) {C : ℝ} {F : (Fin k → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {G : Fin d → (Fin k → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hF : Good C F)
    (hG : ∀ j, Good C (G j)) {T : ℝ≥0} {y : ℝ≥0 → Ω → Fin n → ℝ} {u : ℝ≥0 → Ω → Fin k → ℝ}
    (hy : IsStronglyProgressive (brownianFiltration hB) y)
    (hu : IsStronglyProgressive (brownianFiltration hB) u)
    (q : ℕ) (hq : 1 ≤ q) {KZ2 KZ4 : ℝ} (hKZ2 : 0 ≤ KZ2) (hKZ4 : 0 ≤ KZ4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (τ : ℝ≥0) (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∀ (ue : ℝ≥0 → Ω → Fin k → ℝ) (Z X a : ℝ≥0 → Ω → Fin n → ℝ)
        (c : Fin d → ℝ≥0 → Ω → Fin n → ℝ),
      IsStronglyProgressive (brownianFiltration hB) ue →
      (∀ s ω, ¬ (τ ≤ s ∧ (s : ℝ) ≤ τ + ε) → ue s ω = u s ω) →
      IsStronglyProgressive (brownianFiltration hB) Z → AllMom P T Z →
      (∀ t ≤ T, ∫ ω, ‖Z t ω‖ ^ (2 * q) ∂P ≤ KZ2 * ε ^ q) →
      (∀ t ≤ T, ∫ ω, ‖Z t ω‖ ^ (2 * (2 * q)) ∂P ≤ KZ4 * ε ^ (2 * q)) →
      IsItoProcess (brownianFiltration hB) P T B 0 a c X → AllMom P T X →
      (∀ s ω, ‖a s ω‖ ≤ C * ‖X s ω‖ + C * ‖Z s ω‖ ^ 2
        + ‖(jac (F (ue s ω)) (y s ω) - jac (F (u s ω)) (y s ω)) *ᵥ Z s ω‖) →
      (∀ j s ω, ‖c j s ω‖ ≤ C * ‖X s ω‖ + C * ‖Z s ω‖ ^ 2
        + ‖(jac (G j (ue s ω)) (y s ω) - jac (G j (u s ω)) (y s ω)) *ᵥ Z s ω‖) →
      ∀ t ≤ T, ∫ ω, ‖X t ω‖ ^ (2 * q) ∂P ≤ K * ε ^ (2 * q) := by
  have hC := hF.C0
  obtain ⟨K, hK0, hK⟩ := gm (ι := Fin n) hB T C hC q hq
  refine ⟨K * (2 * C ^ (2 * q) * KZ4 + 2 * (2 * C) ^ (2 * q) * KZ2), by positivity,
    fun τ ε hε hε1 ue Z X a c hue hueoff hZ hZm hZ2 hZ4 hX hXm ha hc t ht => ?_⟩
  set A1 : ℝ := C ^ (2 * q) * (KZ4 * ε ^ (2 * q)) with hA1
  set A2 : ℝ := (2 * C) ^ (2 * q) * (KZ2 * ε ^ q) with hA2
  have hA10 : 0 ≤ A1 := by positivity
  have hA20 : 0 ≤ A2 := by positivity
  obtain ⟨S4, -, hS4⟩ := momBdd_bound hZ (hZm (2 * (2 * q)))
  obtain ⟨S2, -, hS2⟩ := momBdd_bound hZ (hZm (2 * q))
  have hm1 : ∀ s ≤ T, Integrable (fun ω => (C * ‖Z s ω‖ ^ 2) ^ (2 * q)) P ∧
      ∫ ω, (C * ‖Z s ω‖ ^ 2) ^ (2 * q) ∂P ≤ A1 := by
    intro s hs
    have e : (fun ω => (C * ‖Z s ω‖ ^ 2) ^ (2 * q)) =
        fun ω => C ^ (2 * q) * ‖Z s ω‖ ^ (2 * (2 * q)) := by
      funext ω; rw [mul_pow, ← pow_mul]
    rw [e]
    refine ⟨(hS4 s hs).1.const_mul _, ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hZ4 s hs) (by positivity)
  have hm2 : ∀ (H : (Fin k → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)), Good C H → ∀ s ≤ T,
      Integrable (fun ω => ‖(jac (H (ue s ω)) (y s ω) - jac (H (u s ω)) (y s ω)) *ᵥ Z s ω‖
        ^ (2 * q)) P ∧
      ∫ ω, ‖(jac (H (ue s ω)) (y s ω) - jac (H (u s ω)) (y s ω)) *ᵥ Z s ω‖ ^ (2 * q) ∂P
        ≤ A2 := by
    intro H hH s hs
    refine int_bound (G := fun ω => 2 * C * ‖Z s ω‖) (fun ω => norm_nonneg _)
      (prog_meas (djac_prog hH hy hu hue hZ).norm s) (fun ω => hH.djac_le _ _ _ _) ?_ ?_
    · have e : (fun ω => (2 * C * ‖Z s ω‖) ^ (2 * q)) =
          fun ω => (2 * C) ^ (2 * q) * ‖Z s ω‖ ^ (2 * q) := by
        funext ω; rw [mul_pow]
      rw [e]; exact (hS2 s hs).1.const_mul _
    · have e : (fun ω => (2 * C * ‖Z s ω‖) ^ (2 * q)) =
          fun ω => (2 * C) ^ (2 * q) * ‖Z s ω‖ ^ (2 * q) := by
        funext ω; rw [mul_pow]
      simp only [e]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hZ2 s hs) (by positivity)
  have hspike : ∀ (H : (Fin k → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) s ω,
      ¬ (τ ≤ s ∧ (s : ℝ) ≤ τ + ε) →
        ‖(jac (H (ue s ω)) (y s ω) - jac (H (u s ω)) (y s ω)) *ᵥ Z s ω‖ = 0 := by
    intro H s ω hs
    rw [hueoff s ω hs, sub_self, Matrix.zero_mulVec, norm_zero]
  have h := hK τ ε hε X a c (fun s ω => C * ‖Z s ω‖ ^ 2)
    (fun s ω => ‖(jac (F (ue s ω)) (y s ω) - jac (F (u s ω)) (y s ω)) *ᵥ Z s ω‖)
    (fun _ s ω => C * ‖Z s ω‖ ^ 2)
    (fun j s ω => ‖(jac (G j (ue s ω)) (y s ω) - jac (G j (u s ω)) (y s ω)) *ᵥ Z s ω‖)
    A1 A2 A1 A2 hX (hXm (2 * q)) (sq_prog hZ C) (djac_prog hF hy hu hue hZ).norm
    (fun _ => sq_prog hZ C) (fun j => (djac_prog (hG j) hy hu hue hZ).norm)
    (fun _ _ => by positivity) (fun _ _ => norm_nonneg _) (fun _ _ _ => by positivity)
    (fun _ _ _ => norm_nonneg _) (fun s ω hs => hspike F s ω hs)
    (fun j s ω hs => hspike (G j) s ω hs) ha hc hA10 hA20 hA10 hA20 hm1 (hm2 F hF)
    (fun _ => hm1) (fun j => hm2 (G j) (hG j)) t ht
  refine h.trans ?_
  have hε3 : ε ^ (2 * q) * ε ^ q ≤ ε ^ (2 * q) := by
    have : ε ^ q ≤ 1 := pow_le_one₀ hε.le hε1
    have : 0 ≤ ε ^ (2 * q) := by positivity
    nlinarith
  have hε2 : ε ^ q * ε ^ q = ε ^ (2 * q) := by rw [← pow_add]; ring_nf
  have e1 : A1 + ε ^ (2 * q) * A2 + A1 + ε ^ q * A2 =
      2 * C ^ (2 * q) * KZ4 * ε ^ (2 * q) + (2 * C) ^ (2 * q) * KZ2 * (ε ^ (2 * q) * ε ^ q)
        + (2 * C) ^ (2 * q) * KZ2 * (ε ^ q * ε ^ q) := by
    rw [hA1, hA2]; ring
  rw [e1, hε2]
  have : (2 * C) ^ (2 * q) * KZ2 * (ε ^ (2 * q) * ε ^ q) ≤ (2 * C) ^ (2 * q) * KZ2 * ε ^ (2 * q) :=
    mul_le_mul_of_nonneg_left hε3 (by positivity)
  have hK' : K * (2 * C ^ (2 * q) * KZ4 * ε ^ (2 * q) + (2 * C) ^ (2 * q) * KZ2 *
      (ε ^ (2 * q) * ε ^ q) + (2 * C) ^ (2 * q) * KZ2 * ε ^ (2 * q)) ≤
      K * (2 * C ^ (2 * q) * KZ4 * ε ^ (2 * q) + (2 * C) ^ (2 * q) * KZ2 * ε ^ (2 * q)
        + (2 * C) ^ (2 * q) * KZ2 * ε ^ (2 * q)) := by gcongr
  refine hK'.trans (le_of_eq ?_)
  ring

end Stages2

section Stages3

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {n k : ℕ}

theorem R2_trunc_fam {C : ℝ} {ι : Type*} [Fintype ι]
    {Fs : ι → (Fin k → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hFs : ∀ i, Good C (Fs i))
    {η : ℝ} (hη : 0 < η) {R : ℝ} (hR : 0 < R) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ i v x z,
      ‖Fs i v (x + z) - Fs i v x - fderiv ℝ (Fs i v) x z - (1 / 2 : ℝ) • d2 (Fs i v) x z‖ ≤
        η * ‖z‖ ^ 2 + 2 * C * ‖z‖ ^ 2 * ((‖x‖ ^ 2 + ‖v‖ ^ 2) / R ^ 2)
          + 2 * C * ‖z‖ ^ 4 * S := by
  have h := fun i => (hFs i).R2_trunc hη hR
  choose δ hδ hb using h
  refine ⟨∑ i, 1 / δ i ^ 2, Finset.sum_nonneg fun i _ => by positivity, fun i v x z => ?_⟩
  refine (hb i v x z).trans ?_
  have hC := (hFs i).C0
  have hle : 1 / δ i ^ 2 ≤ ∑ i, 1 / δ i ^ 2 :=
    Finset.single_le_sum (f := fun i => 1 / δ i ^ 2) (fun i _ => by positivity)
      (Finset.mem_univ i)
  have e : 2 * C * ‖z‖ ^ 4 / δ i ^ 2 = 2 * C * ‖z‖ ^ 4 * (1 / δ i ^ 2) := by ring
  rw [e]
  have : 0 ≤ 2 * C * ‖z‖ ^ 4 := by positivity
  have := mul_le_mul_of_nonneg_left hle this
  linarith

theorem f1sq_alg {z w y1 m ε η R S C : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) (hy1 : 0 ≤ y1)
    (hm : 0 ≤ m) (hε : 0 < ε) (hη : 0 ≤ η) (hR : 0 < R) (hS : 0 ≤ S) (hC : 0 ≤ C) :
    (η * z ^ 2 + 2 * C * z ^ 2 * (m / R ^ 2) + 2 * C * z ^ 4 * S + C * w * (z + y1)) ^ 2 ≤
      4 * (η ^ 2 + C ^ 2 * ε) * z ^ 4 + 4 * (2 * C ^ 2 / (R ^ 4 * ε ^ 2) + 4 * C ^ 2 * S ^ 2) * z ^ 8
        + 8 * C ^ 2 * ε ^ 2 / R ^ 4 * m ^ 4 + 8 * C ^ 2 / ε * w ^ 4 + 4 * C ^ 2 * ε * y1 ^ 4 := by
  set a := η * z ^ 2
  set b := 2 * C * z ^ 2 * (m / R ^ 2) with hbdef
  set c := 2 * C * z ^ 4 * S
  set e := C * w * (z + y1) with hedef
  have h1 : (a + b + c + e) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - e), sq_nonneg (b - c),
      sq_nonneg (b - e), sq_nonneg (c - e)]
  have k1 : z ^ 4 * m ^ 2 ≤ (z ^ 8 / ε ^ 2 + ε ^ 2 * m ^ 4) / 2 := by
    rw [show (z ^ 8 / ε ^ 2 + ε ^ 2 * m ^ 4) / 2 = (z ^ 8 + ε ^ 4 * m ^ 4) / (2 * ε ^ 2) by
      field_simp, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (z ^ 4 - ε ^ 2 * m ^ 2)]
  have k2 : ∀ t : ℝ, w ^ 2 * t ^ 2 ≤ (w ^ 4 / ε + ε * t ^ 4) / 2 := by
    intro t
    rw [show (w ^ 4 / ε + ε * t ^ 4) / 2 = (w ^ 4 + ε ^ 2 * t ^ 4) / (2 * ε) by
      field_simp, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (w ^ 2 - ε * t ^ 2)]
  have hb2 : b ^ 2 ≤ 4 * C ^ 2 / R ^ 4 * ((z ^ 8 / ε ^ 2 + ε ^ 2 * m ^ 4) / 2) := by
    have : b ^ 2 = 4 * C ^ 2 / R ^ 4 * (z ^ 4 * m ^ 2) := by rw [hbdef]; field_simp; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left k1 (by positivity)
  have he2 : e ^ 2 ≤ C ^ 2 * (2 * ((w ^ 4 / ε + ε * z ^ 4) / 2)
      + 2 * ((w ^ 4 / ε + ε * y1 ^ 4) / 2)) := by
    have : e ^ 2 = C ^ 2 * (w ^ 2 * (z + y1) ^ 2) := by rw [hedef]; ring
    rw [this]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h3 : w ^ 2 * (z + y1) ^ 2 ≤ 2 * (w ^ 2 * z ^ 2) + 2 * (w ^ 2 * y1 ^ 2) := by
      nlinarith [sq_nonneg (z - y1), sq_nonneg w]
    have := k2 z
    have := k2 y1
    linarith
  calc _ ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2) := h1
    _ ≤ 4 * (a ^ 2 + 4 * C ^ 2 / R ^ 4 * ((z ^ 8 / ε ^ 2 + ε ^ 2 * m ^ 4) / 2) + c ^ 2
        + C ^ 2 * (2 * ((w ^ 4 / ε + ε * z ^ 4) / 2) + 2 * ((w ^ 4 / ε + ε * y1 ^ 4) / 2))) := by
        gcongr
    _ = _ := by
        field_simp
        ring

theorem int_bound' {f H : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hfm : AEStronglyMeasurable f P) {p : ℕ}
    (hfH : ∀ ω, f ω ^ p ≤ H ω) (hH : Integrable H P) {A : ℝ} (hA : ∫ ω, H ω ∂P ≤ A) :
    Integrable (fun ω => f ω ^ p) P ∧ ∫ ω, f ω ^ p ∂P ≤ A := by
  have hi : Integrable (fun ω => f ω ^ p) P :=
    Integrable.mono' hH (hfm.pow p) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (pow_nonneg (hf0 ω) p)]; exact hfH ω)
  exact ⟨hi, (integral_mono hi hH hfH).trans hA⟩

theorem int_lin2 {X1 X2 : Ω → ℝ} {c1 c2 b1 b2 : ℝ} (i1 : Integrable X1 P) (i2 : Integrable X2 P)
    (hb1 : ∫ ω, X1 ω ∂P ≤ b1) (hb2 : ∫ ω, X2 ω ∂P ≤ b2) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) :
    Integrable (fun ω => c1 * X1 ω + c2 * X2 ω) P ∧
      ∫ ω, (c1 * X1 ω + c2 * X2 ω) ∂P ≤ c1 * b1 + c2 * b2 := by
  have j1 : Integrable (fun ω => c1 * X1 ω) P := i1.const_mul _
  have j2 : Integrable (fun ω => c2 * X2 ω) P := i2.const_mul _
  refine ⟨j1.add j2, ?_⟩
  rw [integral_add j1 j2, integral_const_mul, integral_const_mul]
  gcongr

theorem int_lin5 {X1 X2 X3 X4 X5 : Ω → ℝ} {c1 c2 c3 c4 c5 b1 b2 b3 b4 b5 : ℝ}
    (i1 : Integrable X1 P) (i2 : Integrable X2 P) (i3 : Integrable X3 P) (i4 : Integrable X4 P)
    (i5 : Integrable X5 P) (hb1 : ∫ ω, X1 ω ∂P ≤ b1) (hb2 : ∫ ω, X2 ω ∂P ≤ b2)
    (hb3 : ∫ ω, X3 ω ∂P ≤ b3) (hb4 : ∫ ω, X4 ω ∂P ≤ b4) (hb5 : ∫ ω, X5 ω ∂P ≤ b5)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4) (hc5 : 0 ≤ c5) :
    Integrable (fun ω => c1 * X1 ω + c2 * X2 ω + c3 * X3 ω + c4 * X4 ω + c5 * X5 ω) P ∧
      ∫ ω, (c1 * X1 ω + c2 * X2 ω + c3 * X3 ω + c4 * X4 ω + c5 * X5 ω) ∂P ≤
        c1 * b1 + c2 * b2 + c3 * b3 + c4 * b4 + c5 * b5 := by
  have j1 : Integrable (fun ω => c1 * X1 ω) P := i1.const_mul _
  have j2 : Integrable (fun ω => c2 * X2 ω) P := i2.const_mul _
  have j3 : Integrable (fun ω => c3 * X3 ω) P := i3.const_mul _
  have j4 : Integrable (fun ω => c4 * X4 ω) P := i4.const_mul _
  have j5 : Integrable (fun ω => c5 * X5 ω) P := i5.const_mul _
  have j12 : Integrable (fun ω => c1 * X1 ω + c2 * X2 ω) P := j1.add j2
  have j123 : Integrable (fun ω => c1 * X1 ω + c2 * X2 ω + c3 * X3 ω) P := j12.add j3
  have j1234 : Integrable (fun ω => c1 * X1 ω + c2 * X2 ω + c3 * X3 ω + c4 * X4 ω) P :=
    j123.add j4
  refine ⟨j1234.add j5, ?_⟩
  rw [integral_add j1234 j5, integral_add j123 j4, integral_add j12 j3, integral_add j1 j2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul]
  gcongr

theorem mprime_mom {𝓕 : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {y : ℝ≥0 → Ω → Fin n → ℝ}
    {u : ℝ≥0 → Ω → Fin k → ℝ} (hy : IsStronglyProgressive 𝓕 y) (hu : IsStronglyProgressive 𝓕 u)
    (hym : AllMom P T y) (hum : AllMom P T u) (v0 : Fin k → ℝ) :
    ∃ SM : ℝ, 0 ≤ SM ∧ ∀ s ≤ T,
      Integrable (fun ω => (‖y s ω‖ ^ 2 + (‖v0‖ + ‖u s ω‖) ^ 2) ^ 4) P ∧
      ∫ ω, (‖y s ω‖ ^ 2 + (‖v0‖ + ‖u s ω‖) ^ 2) ^ 4 ∂P ≤ SM := by
  obtain ⟨Sy, hSy0, hSy⟩ := momBdd_bound hy (hym 8)
  obtain ⟨Su, hSu0, hSu⟩ := momBdd_bound hu (hum 8)
  refine ⟨8 * Sy + 1024 * Su + 1024 * ‖v0‖ ^ 8, by positivity, fun s hs => ?_⟩
  have hpt : ∀ ω, (‖y s ω‖ ^ 2 + (‖v0‖ + ‖u s ω‖) ^ 2) ^ 4 ≤
      8 * ‖y s ω‖ ^ 8 + 1024 * ‖u s ω‖ ^ 8 + 1024 * ‖v0‖ ^ 8 := by
    intro ω
    have a1 := pow_add_le (sq_nonneg ‖y s ω‖) (sq_nonneg (‖v0‖ + ‖u s ω‖)) 3
    have a2 := pow_add_le (norm_nonneg v0) (norm_nonneg (u s ω)) 7
    have e1 : (‖y s ω‖ ^ 2) ^ (3 + 1) = ‖y s ω‖ ^ 8 := by ring
    have e2 : ((‖v0‖ + ‖u s ω‖) ^ 2) ^ (3 + 1) = (‖v0‖ + ‖u s ω‖) ^ (7 + 1) := by ring
    rw [e1, e2] at a1
    norm_num at a1 a2
    nlinarith
  have hm : AEStronglyMeasurable (fun ω => (‖y s ω‖ ^ 2 + (‖v0‖ + ‖u s ω‖) ^ 2) ^ 4) P :=
    prog_meas (prog_comp (by fun_prop : Continuous fun q : (Fin n → ℝ) × (Fin k → ℝ) =>
      (‖q.1‖ ^ 2 + (‖v0‖ + ‖q.2‖) ^ 2) ^ 4) (prog_pair hy hu)) s
  have h2 := int_lin2 (c1 := 8) (c2 := 1024) (hSy s hs).1 (hSu s hs).1 (hSy s hs).2
    (hSu s hs).2 (by norm_num) (by norm_num)
  have iH : Integrable (fun ω => 8 * ‖y s ω‖ ^ 8 + 1024 * ‖u s ω‖ ^ 8 + 1024 * ‖v0‖ ^ 8) P :=
    h2.1.add (integrable_const _)
  have hi : Integrable (fun ω => (‖y s ω‖ ^ 2 + (‖v0‖ + ‖u s ω‖) ^ 2) ^ 4) P :=
    Integrable.mono' iH hm (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt ω)
  refine ⟨hi, (integral_mono hi iH hpt).trans ?_⟩
  rw [integral_add h2.1 (integrable_const _)]
  have hP1 : P.real Set.univ = 1 := by simp
  simp only [integral_const, smul_eq_mul, hP1, one_mul]
  linarith [h2.2]

theorem R2e_prog {C : ℝ} {H : (Fin k → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hH : Good C H)
    {𝓕 : Filtration ℝ≥0 mΩ} {y xe Y1 : ℝ≥0 → Ω → Fin n → ℝ} {ue : ℝ≥0 → Ω → Fin k → ℝ}
    (hy : IsStronglyProgressive 𝓕 y) (hue : IsStronglyProgressive 𝓕 ue)
    (hxe : IsStronglyProgressive 𝓕 xe) (hY1 : IsStronglyProgressive 𝓕 Y1) :
    IsStronglyProgressive 𝓕 (fun s ω =>
      ‖H (ue s ω) (xe s ω) - H (ue s ω) (y s ω) - fderiv ℝ (H (ue s ω)) (y s ω) (xe s ω - y s ω)
        - (1 / 2 : ℝ) • d2 (H (ue s ω)) (y s ω) (xe s ω - y s ω)‖
      + C * ‖xe s ω - y s ω - Y1 s ω‖ * (‖xe s ω - y s ω‖ + ‖Y1 s ω‖)) := by
  have c1 : Continuous (fun q : (Fin n → ℝ) × (Fin k → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) =>
      H q.2.1 q.2.2.1) :=
    hH.cont.comp (by fun_prop : Continuous fun q : (Fin n → ℝ) × (Fin k → ℝ) × (Fin n → ℝ) ×
      (Fin n → ℝ) => (q.2.2.1, q.2.1))
  have c2 : Continuous (fun q : (Fin n → ℝ) × (Fin k → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) =>
      H q.2.1 q.1) :=
    hH.cont.comp (by fun_prop : Continuous fun q : (Fin n → ℝ) × (Fin k → ℝ) × (Fin n → ℝ) ×
      (Fin n → ℝ) => (q.1, q.2.1))
  have c3 : Continuous (fun q : (Fin n → ℝ) × (Fin k → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) =>
      fderiv ℝ (H q.2.1) q.1 (q.2.2.1 - q.1)) :=
    hH.cont_d1.comp (by fun_prop : Continuous fun q : (Fin n → ℝ) × (Fin k → ℝ) × (Fin n → ℝ) ×
      (Fin n → ℝ) => ((q.1, q.2.1), q.2.2.1 - q.1))
  have c4 : Continuous (fun q : (Fin n → ℝ) × (Fin k → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) =>
      d2 (H q.2.1) q.1 (q.2.2.1 - q.1)) :=
    hH.cont_d2.comp (by fun_prop : Continuous fun q : (Fin n → ℝ) × (Fin k → ℝ) × (Fin n → ℝ) ×
      (Fin n → ℝ) => ((q.1, q.2.1), q.2.2.1 - q.1))
  have c5 : Continuous (fun q : (Fin n → ℝ) × (Fin k → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) =>
      C * ‖q.2.2.1 - q.1 - q.2.2.2‖ * (‖q.2.2.1 - q.1‖ + ‖q.2.2.2‖)) := by fun_prop
  have hc : Continuous (fun q : (Fin n → ℝ) × (Fin k → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) =>
      ‖H q.2.1 q.2.2.1 - H q.2.1 q.1 - fderiv ℝ (H q.2.1) q.1 (q.2.2.1 - q.1)
        - (1 / 2 : ℝ) • d2 (H q.2.1) q.1 (q.2.2.1 - q.1)‖
      + C * ‖q.2.2.1 - q.1 - q.2.2.2‖ * (‖q.2.2.1 - q.1‖ + ‖q.2.2.2‖)) :=
    (((c1.sub c2).sub c3).sub (c4.const_smul (1 / 2 : ℝ))).norm.add c5
  have h := prog_comp hc (prog_pair hy (prog_pair hue (prog_pair hxe hY1)))
  dsimp only at h
  exact h

theorem dd2_prog {C : ℝ} {H : (Fin k → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hH : Good C H)
    {𝓕 : Filtration ℝ≥0 mΩ} {y Z : ℝ≥0 → Ω → Fin n → ℝ} {u ue : ℝ≥0 → Ω → Fin k → ℝ}
    (hy : IsStronglyProgressive 𝓕 y) (hu : IsStronglyProgressive 𝓕 u)
    (hue : IsStronglyProgressive 𝓕 ue) (hZ : IsStronglyProgressive 𝓕 Z) :
    IsStronglyProgressive 𝓕
      (fun s ω => d2 (H (ue s ω)) (y s ω) (Z s ω) - d2 (H (u s ω)) (y s ω) (Z s ω)) := by
  have h1 : Continuous (fun q : (Fin n → ℝ) × (Fin k → ℝ) × (Fin k → ℝ) × (Fin n → ℝ) =>
      d2 (H q.2.2.1) q.1 q.2.2.2) :=
    hH.cont_d2.comp (by fun_prop : Continuous fun q : (Fin n → ℝ) × (Fin k → ℝ) × (Fin k → ℝ) ×
      (Fin n → ℝ) => ((q.1, q.2.2.1), q.2.2.2))
  have h2 : Continuous (fun q : (Fin n → ℝ) × (Fin k → ℝ) × (Fin k → ℝ) × (Fin n → ℝ) =>
      d2 (H q.2.1) q.1 q.2.2.2) :=
    hH.cont_d2.comp (by fun_prop : Continuous fun q : (Fin n → ℝ) × (Fin k → ℝ) × (Fin k → ℝ) ×
      (Fin n → ℝ) => ((q.1, q.2.1), q.2.2.2))
  exact prog_comp (h1.sub h2) (prog_pair hy (prog_pair hu (prog_pair hue hZ)))

end Stages3

section Stages4

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {n k : ℕ}

theorem prog_sub2 {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {x x' : ℝ≥0 → Ω → E} (hx : IsStronglyProgressive 𝓕 x) (hx' : IsStronglyProgressive 𝓕 x') :
    IsStronglyProgressive 𝓕 (fun s ω => x s ω - x' s ω) := by
  have h := prog_comp (continuous_sub : Continuous fun q : E × E => q.1 - q.2) (prog_pair hx hx')
  dsimp only at h
  exact h

theorem prog_add2 {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {x x' : ℝ≥0 → Ω → E} (hx : IsStronglyProgressive 𝓕 x) (hx' : IsStronglyProgressive 𝓕 x') :
    IsStronglyProgressive 𝓕 (fun s ω => x s ω + x' s ω) := by
  have h := prog_comp (continuous_add : Continuous fun q : E × E => q.1 + q.2) (prog_pair hx hx')
  dsimp only at h
  exact h

theorem f2_bound {C : ℝ} {H : (Fin k → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hH : Good C H)
    (v ve : Fin k → ℝ) (x Z W : Fin n → ℝ) :
    (‖(jac (H ve) x - jac (H v) x) *ᵥ W‖ + ‖d2 (H ve) x Z - d2 (H v) x Z‖) ^ (2 * 1) ≤
      8 * C ^ 2 * ‖W‖ ^ 2 + 8 * C ^ 2 * ‖Z‖ ^ 4 := by
  have hC := hH.C0
  have h1 := hH.djac_le v ve x W
  have h2 : ‖d2 (H ve) x Z - d2 (H v) x Z‖ ≤ 2 * C * ‖Z‖ ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have := hH.d2_le ve x Z
    have := hH.d2_le v x Z
    linarith
  have h3 := add_le_add h1 h2
  have h0 : 0 ≤ ‖(jac (H ve) x - jac (H v) x) *ᵥ W‖ + ‖d2 (H ve) x Z - d2 (H v) x Z‖ :=
    add_nonneg (norm_nonneg _) (norm_nonneg _)
  refine (pow_le_pow_left₀ h0 h3 (2 * 1)).trans ?_
  have e : ∀ p q : ℝ, (2 * C * p + 2 * C * q ^ 2) ^ (2 * 1) ≤ 8 * C ^ 2 * p ^ 2
      + 8 * C ^ 2 * q ^ 4 := by
    intro p q
    rw [show (2:ℕ) * 1 = 2 from rfl]
    nlinarith [sq_nonneg (2 * C * p - 2 * C * q ^ 2)]
  exact e _ _

theorem f1_bound {C : ℝ} {H : (Fin k → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hH : Good C H)
    {η R S ε : ℝ} (hη : 0 ≤ η) (hR : 0 < R) (hS : 0 ≤ S) (hε : 0 < ε)
    (hRS : ∀ v x z, ‖H v (x + z) - H v x - fderiv ℝ (H v) x z - (1 / 2 : ℝ) • d2 (H v) x z‖ ≤
        η * ‖z‖ ^ 2 + 2 * C * ‖z‖ ^ 2 * ((‖x‖ ^ 2 + ‖v‖ ^ 2) / R ^ 2) + 2 * C * ‖z‖ ^ 4 * S)
    (v : Fin k → ℝ) (α : ℝ) (hv : ‖v‖ ≤ α) (x xe Y1 : Fin n → ℝ) :
    (‖H v xe - H v x - fderiv ℝ (H v) x (xe - x) - (1 / 2 : ℝ) • d2 (H v) x (xe - x)‖
        + C * ‖xe - x - Y1‖ * (‖xe - x‖ + ‖Y1‖)) ^ (2 * 1) ≤
      4 * (η ^ 2 + C ^ 2 * ε) * ‖xe - x‖ ^ 4
        + 4 * (2 * C ^ 2 / (R ^ 4 * ε ^ 2) + 4 * C ^ 2 * S ^ 2) * ‖xe - x‖ ^ 8
        + 8 * C ^ 2 * ε ^ 2 / R ^ 4 * (‖x‖ ^ 2 + α ^ 2) ^ 4
        + 8 * C ^ 2 / ε * ‖xe - x - Y1‖ ^ 4 + 4 * C ^ 2 * ε * ‖Y1‖ ^ 4 := by
  have hC := hH.C0
  have hR2 := hRS v x (xe - x)
  rw [add_sub_cancel] at hR2
  have hM : (‖x‖ ^ 2 + ‖v‖ ^ 2) / R ^ 2 ≤ (‖x‖ ^ 2 + α ^ 2) / R ^ 2 := by
    gcongr
  have hM2 := mul_le_mul_of_nonneg_left hM (by positivity : (0:ℝ) ≤ 2 * C * ‖xe - x‖ ^ 2)
  have hG1 : ‖H v xe - H v x - fderiv ℝ (H v) x (xe - x) - (1 / 2 : ℝ) • d2 (H v) x (xe - x)‖
        + C * ‖xe - x - Y1‖ * (‖xe - x‖ + ‖Y1‖) ≤
      η * ‖xe - x‖ ^ 2 + 2 * C * ‖xe - x‖ ^ 2 * ((‖x‖ ^ 2 + α ^ 2) / R ^ 2)
        + 2 * C * ‖xe - x‖ ^ 4 * S + C * ‖xe - x - Y1‖ * (‖xe - x‖ + ‖Y1‖) := by
    linarith
  have h0 : 0 ≤ ‖H v xe - H v x - fderiv ℝ (H v) x (xe - x) - (1 / 2 : ℝ) • d2 (H v) x (xe - x)‖
        + C * ‖xe - x - Y1‖ * (‖xe - x‖ + ‖Y1‖) := by positivity
  refine (pow_le_pow_left₀ h0 hG1 (2 * 1)).trans ?_
  have hα : 0 ≤ α := (norm_nonneg v).trans hv
  exact f1sq_alg (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (by positivity) hε hη hR hS hC

theorem final_alg {K C η S ε δ0 KZ4 KZ8 KW2 KW4 KY4 SM A1 A2 : ℝ} (hK0 : 0 ≤ K) (hC : 0 ≤ C)
    (hS0 : 0 ≤ S) (hKZ4 : 0 ≤ KZ4) (hKZ8 : 0 ≤ KZ8) (hKW2 : 0 ≤ KW2) (hKW4 : 0 ≤ KW4)
    (hKY4 : 0 ≤ KY4) (hSM0 : 0 ≤ SM) (hε : 0 < ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hη2 : η * (24 * (K * KZ4 + 1)) ≤ δ0) (hδ0 : 0 < δ0)
    (hεQ : ε * (3 * ((2 * K * (4 * C ^ 2 * KZ4 + 16 * C ^ 2 * S ^ 2 * KZ8 + 8 * C ^ 2 * KW4
      + 4 * C ^ 2 * KY4) + 16 * K * C ^ 2 * (KW2 + KZ4)) + 1)) ≤ δ0)
    (hA1 : A1 = 4 * (η ^ 2 + C ^ 2 * ε) * (KZ4 * ε ^ 2)
      + 4 * (2 * C ^ 2 / ((1 + 48 * (K * C ^ 2 * (KZ8 + SM)) / δ0) ^ 4 * ε ^ 2)
        + 4 * C ^ 2 * S ^ 2) * (KZ8 * ε ^ 4)
      + 8 * C ^ 2 * ε ^ 2 / (1 + 48 * (K * C ^ 2 * (KZ8 + SM)) / δ0) ^ 4 * SM
      + 8 * C ^ 2 / ε * (KW4 * ε ^ 4) + 4 * C ^ 2 * ε * (KY4 * ε ^ 2))
    (hA2 : A2 = 8 * C ^ 2 * (KW2 * ε ^ 2) + 8 * C ^ 2 * (KZ4 * ε ^ 2)) :
    K * (A1 + ε ^ (2 * 1) * A2 + A1 + ε ^ 1 * A2) ≤ δ0 * ε ^ 2 := by
  obtain ⟨Q2, hQ2⟩ : ∃ Q2 : ℝ, Q2 = K * C ^ 2 * (KZ8 + SM) := ⟨_, rfl⟩
  have hQ20 : 0 ≤ Q2 := by rw [hQ2]; positivity
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 1 + 48 * Q2 / δ0 := ⟨_, rfl⟩
  rw [← hQ2, ← hRdef] at hA1
  have hR1 : 1 ≤ R := by
    have : 0 ≤ 48 * Q2 / δ0 := by positivity
    linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨P1', hP1'⟩ : ∃ P1' : ℝ, P1' = 4 * C ^ 2 * KZ4 + 16 * C ^ 2 * S ^ 2 * KZ8
    + 8 * C ^ 2 * KW4 + 4 * C ^ 2 * KY4 := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = 2 * K * P1' + 16 * K * C ^ 2 * (KW2 + KZ4) := ⟨_, rfl⟩
  rw [← hP1', ← hQdef] at hεQ
  have hQ0 : 0 ≤ Q := by rw [hQdef, hP1']; positivity
  obtain ⟨P1, hP1⟩ : ∃ P1 : ℝ, P1 = 4 * C ^ 2 * KZ4 + 16 * C ^ 2 * S ^ 2 * KZ8 * ε
    + 8 * C ^ 2 * KW4 + 4 * C ^ 2 * KY4 := ⟨_, rfl⟩
  obtain ⟨T1, hT1⟩ : ∃ T1 : ℝ, T1 = 8 * K * η ^ 2 * KZ4 := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T2 : ℝ, T2 = 16 * Q2 / R ^ 4 := ⟨_, rfl⟩
  have eA : K * (A1 + ε ^ (2 * 1) * A2 + A1 + ε ^ 1 * A2) =
      ε ^ 2 * (T1 + T2 + ε * (2 * K * P1)
        + (ε ^ 2 + ε) * (K * 8 * C ^ 2 * (KW2 + KZ4))) := by
    have e1 : 2 * C ^ 2 / (R ^ 4 * ε ^ 2) * (KZ8 * ε ^ 4) = 2 * C ^ 2 * KZ8 * ε ^ 2 / R ^ 4 := by
      field_simp
    have e2 : 8 * C ^ 2 / ε * (KW4 * ε ^ 4) = 8 * C ^ 2 * KW4 * ε ^ 3 := by
      field_simp
    have hA1' : A1 = 4 * (η ^ 2 + C ^ 2 * ε) * (KZ4 * ε ^ 2) + 4 * (2 * C ^ 2 * KZ8 * ε ^ 2 / R ^ 4)
        + 16 * C ^ 2 * S ^ 2 * KZ8 * ε ^ 4 + 8 * C ^ 2 * ε ^ 2 / R ^ 4 * SM
        + 8 * C ^ 2 * KW4 * ε ^ 3 + 4 * C ^ 2 * ε * (KY4 * ε ^ 2) := by
      rw [hA1, ← e1, ← e2]; ring
    rw [hA1', hA2, hT1, hT2, hP1, hQ2]
    ring
  rw [eA]
  have hP1le : P1 ≤ P1' := by
    have h16 : 0 ≤ 16 * C ^ 2 * S ^ 2 * KZ8 := by positivity
    have : 16 * C ^ 2 * S ^ 2 * KZ8 * ε ≤ 16 * C ^ 2 * S ^ 2 * KZ8 := by
      have := mul_le_mul_of_nonneg_left hε1 h16
      linarith
    rw [hP1, hP1']; linarith
  have i1 : ε * (2 * K * P1) ≤ ε * (2 * K * P1') :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP1le (by positivity)) hε.le
  have hε2 : ε ^ 2 ≤ ε := by
    calc ε ^ 2 = ε * ε := sq ε
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hε1 hε.le
      _ = ε := one_mul ε
  have i2 : (ε ^ 2 + ε) * (K * 8 * C ^ 2 * (KW2 + KZ4)) ≤ (2 * ε) * (K * 8 * C ^ 2 * (KW2 + KZ4)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hT1le : T1 ≤ δ0 / 3 := by
    have hP0 : 0 ≤ K * KZ4 := by positivity
    have a1 : η ^ 2 ≤ η := by
      calc η ^ 2 = η * η := sq η
        _ ≤ 1 * η := mul_le_mul_of_nonneg_right hη1 hη0.le
        _ = η := one_mul η
    have a2 : K * KZ4 * η ^ 2 ≤ K * KZ4 * η := mul_le_mul_of_nonneg_left a1 hP0
    have a3 : (K * KZ4 + 1) * η = K * KZ4 * η + η := by ring
    have a4 : η * (24 * (K * KZ4 + 1)) = 24 * (K * KZ4 * η + η) := by ring
    have : T1 = 8 * (K * KZ4 * η ^ 2) := by rw [hT1]; ring
    rw [this]
    linarith
  have hT2le : T2 ≤ δ0 / 3 := by
    have hR4 : R ≤ R ^ 4 := by
      have : 1 ≤ R ^ 3 := one_le_pow₀ hR1
      calc R = R * 1 := (mul_one R).symm
        _ ≤ R * R ^ 3 := mul_le_mul_of_nonneg_left this hR0.le
        _ = R ^ 4 := by ring
    have b1 : 16 * Q2 / R ^ 4 ≤ 16 * Q2 / R :=
      div_le_div_of_nonneg_left (by positivity) hR0 hR4
    have b2 : 16 * Q2 / R ≤ δ0 / 3 := by
      rw [div_le_div_iff₀ hR0 (by norm_num)]
      have : δ0 * R = δ0 + 48 * Q2 := by rw [hRdef]; field_simp
      linarith
    rw [hT2]; linarith
  have hεQle : ε * Q ≤ δ0 / 3 := by
    have : ε * (3 * (Q + 1)) = 3 * (ε * Q) + 3 * ε := by ring
    linarith
  have hsum : T1 + T2 + ε * (2 * K * P1) + (ε ^ 2 + ε) * (K * 8 * C ^ 2 * (KW2 + KZ4)) ≤ δ0 := by
    have : ε * Q = ε * (2 * K * P1') + (2 * ε) * (K * 8 * C ^ 2 * (KW2 + KZ4)) := by
      rw [hQdef]; ring
    linarith
  calc ε ^ 2 * (T1 + T2 + ε * (2 * K * P1) + (ε ^ 2 + ε) * (K * 8 * C ^ 2 * (KW2 + KZ4)))
      ≤ ε ^ 2 * δ0 := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = δ0 * ε ^ 2 := by ring

theorem stage3 (hB : IsStdBrownian P B) {C : ℝ} {F : (Fin k → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {G : Fin d → (Fin k → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hF : Good C F)
    (hG : ∀ j, Good C (G j)) {T : ℝ≥0} {y : ℝ≥0 → Ω → Fin n → ℝ} {u : ℝ≥0 → Ω → Fin k → ℝ}
    (hy : IsStronglyProgressive (brownianFiltration hB) y)
    (hu : IsStronglyProgressive (brownianFiltration hB) u)
    (hym : AllMom P T y) (hum : AllMom P T u) (v0 : Fin k → ℝ)
    {KZ4 KZ8 KW2 KW4 KY4 : ℝ} (hKZ4 : 0 ≤ KZ4) (hKZ8 : 0 ≤ KZ8) (hKW2 : 0 ≤ KW2)
    (hKW4 : 0 ≤ KW4) (hKY4 : 0 ≤ KY4) :
    ∀ δ0 > 0, ∃ ε0 > 0, ∀ (τ : ℝ≥0) (ε : ℝ), 0 < ε → ε ≤ ε0 →
      ∀ (ue : ℝ≥0 → Ω → Fin k → ℝ) (xe Y1 X a : ℝ≥0 → Ω → Fin n → ℝ)
        (c : Fin d → ℝ≥0 → Ω → Fin n → ℝ),
      IsStronglyProgressive (brownianFiltration hB) ue →
      (∀ s ω, ‖ue s ω‖ ≤ ‖v0‖ + ‖u s ω‖) →
      (∀ s ω, ¬ (τ ≤ s ∧ (s : ℝ) ≤ τ + ε) → ue s ω = u s ω) →
      IsStronglyProgressive (brownianFiltration hB) xe →
      IsStronglyProgressive (brownianFiltration hB) Y1 →
      AllMom P T (fun s ω => xe s ω - y s ω) →
      AllMom P T (fun s ω => xe s ω - y s ω - Y1 s ω) → AllMom P T Y1 →
      (∀ t ≤ T, ∫ ω, ‖xe t ω - y t ω‖ ^ 4 ∂P ≤ KZ4 * ε ^ 2) →
      (∀ t ≤ T, ∫ ω, ‖xe t ω - y t ω‖ ^ 8 ∂P ≤ KZ8 * ε ^ 4) →
      (∀ t ≤ T, ∫ ω, ‖xe t ω - y t ω - Y1 t ω‖ ^ 2 ∂P ≤ KW2 * ε ^ 2) →
      (∀ t ≤ T, ∫ ω, ‖xe t ω - y t ω - Y1 t ω‖ ^ 4 ∂P ≤ KW4 * ε ^ 4) →
      (∀ t ≤ T, ∫ ω, ‖Y1 t ω‖ ^ 4 ∂P ≤ KY4 * ε ^ 2) →
      IsItoProcess (brownianFiltration hB) P T B 0 a c X → AllMom P T X →
      (∀ s ω, ‖a s ω‖ ≤ C * ‖X s ω‖
        + (‖F (ue s ω) (xe s ω) - F (ue s ω) (y s ω)
            - fderiv ℝ (F (ue s ω)) (y s ω) (xe s ω - y s ω)
            - (1 / 2 : ℝ) • d2 (F (ue s ω)) (y s ω) (xe s ω - y s ω)‖
          + C * ‖xe s ω - y s ω - Y1 s ω‖ * (‖xe s ω - y s ω‖ + ‖Y1 s ω‖))
        + (‖(jac (F (ue s ω)) (y s ω) - jac (F (u s ω)) (y s ω)) *ᵥ (xe s ω - y s ω - Y1 s ω)‖
          + ‖d2 (F (ue s ω)) (y s ω) (xe s ω - y s ω)
              - d2 (F (u s ω)) (y s ω) (xe s ω - y s ω)‖)) →
      (∀ j s ω, ‖c j s ω‖ ≤ C * ‖X s ω‖
        + (‖G j (ue s ω) (xe s ω) - G j (ue s ω) (y s ω)
            - fderiv ℝ (G j (ue s ω)) (y s ω) (xe s ω - y s ω)
            - (1 / 2 : ℝ) • d2 (G j (ue s ω)) (y s ω) (xe s ω - y s ω)‖
          + C * ‖xe s ω - y s ω - Y1 s ω‖ * (‖xe s ω - y s ω‖ + ‖Y1 s ω‖))
        + (‖(jac (G j (ue s ω)) (y s ω) - jac (G j (u s ω)) (y s ω))
              *ᵥ (xe s ω - y s ω - Y1 s ω)‖
          + ‖d2 (G j (ue s ω)) (y s ω) (xe s ω - y s ω)
              - d2 (G j (u s ω)) (y s ω) (xe s ω - y s ω)‖)) →
      ∀ t ≤ T, ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤ δ0 * ε ^ 2 := by
  have hC := hF.C0
  obtain ⟨K, hK0, hK⟩ := gm (ι := Fin n) hB T C hC 1 le_rfl
  obtain ⟨SM, hSM0, hSM⟩ := mprime_mom hy hu hym hum v0
  intro δ0 hδ0
  set η : ℝ := min 1 (δ0 / (24 * (K * KZ4 + 1))) with hηdef
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η * (24 * (K * KZ4 + 1)) ≤ δ0 := by
    have := min_le_right 1 (δ0 / (24 * (K * KZ4 + 1)))
    rw [← hηdef, le_div_iff₀ (by positivity)] at this
    exact this
  set Q2 : ℝ := K * C ^ 2 * (KZ8 + SM) with hQ2
  have hQ20 : 0 ≤ Q2 := by positivity
  set R : ℝ := 1 + 48 * Q2 / δ0 with hRdef
  have hR1 : 1 ≤ R := by
    have : 0 ≤ 48 * Q2 / δ0 := by positivity
    linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨S1, hS10, hS1⟩ := R2_trunc_fam (ι := Unit) (Fs := fun _ => F) (fun _ => hF) hη0 hR0
  obtain ⟨S2, hS20, hS2⟩ := R2_trunc_fam (Fs := G) hG hη0 hR0
  set S : ℝ := S1 + S2 with hSdef
  have hS0 : 0 ≤ S := by positivity
  have hRS : ∀ (H : (Fin k → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)), (H = F ∨ ∃ j, H = G j) →
      ∀ v x z, ‖H v (x + z) - H v x - fderiv ℝ (H v) x z - (1 / 2 : ℝ) • d2 (H v) x z‖ ≤
        η * ‖z‖ ^ 2 + 2 * C * ‖z‖ ^ 2 * ((‖x‖ ^ 2 + ‖v‖ ^ 2) / R ^ 2) + 2 * C * ‖z‖ ^ 4 * S := by
    intro H hH v x z
    have h4 : 0 ≤ 2 * C * ‖z‖ ^ 4 := by positivity
    rcases hH with rfl | ⟨j, rfl⟩
    · have := hS1 () v x z
      have := mul_le_mul_of_nonneg_left (show S1 ≤ S by linarith) h4
      linarith
    · have := hS2 j v x z
      have := mul_le_mul_of_nonneg_left (show S2 ≤ S by linarith) h4
      linarith
  set P1' : ℝ := 4 * C ^ 2 * KZ4 + 16 * C ^ 2 * S ^ 2 * KZ8 + 8 * C ^ 2 * KW4 + 4 * C ^ 2 * KY4
    with hP1'
  set Q : ℝ := 2 * K * P1' + 16 * K * C ^ 2 * (KW2 + KZ4) with hQdef
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨min 1 (δ0 / (3 * (Q + 1))), lt_min one_pos (by positivity), ?_⟩
  intro τ ε hε hεε0 ue xe Y1 X a c hue hueb hueoff hxe hY1 hZm hWm hY1m hZ4 hZ8 hW2 hW4 hY4
    hX hXm ha hc t ht
  have hε1 : ε ≤ 1 := hεε0.trans (min_le_left _ _)
  have hεQ : ε * (3 * (Q + 1)) ≤ δ0 := by
    have := hεε0.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have hZp : IsStronglyProgressive (brownianFiltration hB) (fun s ω => xe s ω - y s ω) :=
    prog_sub2 hxe hy
  have hWp : IsStronglyProgressive (brownianFiltration hB)
      (fun s ω => xe s ω - y s ω - Y1 s ω) := prog_sub2 hZp hY1
  obtain ⟨_, -, mZ4⟩ := momBdd_bound hZp (hZm 4)
  obtain ⟨_, -, mZ8⟩ := momBdd_bound hZp (hZm 8)
  obtain ⟨_, -, mW2⟩ := momBdd_bound hWp (hWm 2)
  obtain ⟨_, -, mW4⟩ := momBdd_bound hWp (hWm 4)
  obtain ⟨_, -, mY4⟩ := momBdd_bound hY1 (hY1m 4)
  obtain ⟨A1, hA1⟩ : ∃ A1 : ℝ, A1 = 4 * (η ^ 2 + C ^ 2 * ε) * (KZ4 * ε ^ 2)
    + 4 * (2 * C ^ 2 / (R ^ 4 * ε ^ 2) + 4 * C ^ 2 * S ^ 2) * (KZ8 * ε ^ 4)
    + 8 * C ^ 2 * ε ^ 2 / R ^ 4 * SM + 8 * C ^ 2 / ε * (KW4 * ε ^ 4)
    + 4 * C ^ 2 * ε * (KY4 * ε ^ 2) := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A2 : ℝ, A2 = 8 * C ^ 2 * (KW2 * ε ^ 2) + 8 * C ^ 2 * (KZ4 * ε ^ 2) :=
    ⟨_, rfl⟩
  have hA10 : 0 ≤ A1 := by rw [hA1]; positivity
  have hA20 : 0 ≤ A2 := by rw [hA2]; positivity
  have hm1 : ∀ (H : (Fin k → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)), Good C H →
      (H = F ∨ ∃ j, H = G j) → ∀ s ≤ T,
      Integrable (fun ω => (‖H (ue s ω) (xe s ω) - H (ue s ω) (y s ω)
            - fderiv ℝ (H (ue s ω)) (y s ω) (xe s ω - y s ω)
            - (1 / 2 : ℝ) • d2 (H (ue s ω)) (y s ω) (xe s ω - y s ω)‖
          + C * ‖xe s ω - y s ω - Y1 s ω‖ * (‖xe s ω - y s ω‖ + ‖Y1 s ω‖)) ^ (2 * 1)) P ∧
      ∫ ω, (‖H (ue s ω) (xe s ω) - H (ue s ω) (y s ω)
            - fderiv ℝ (H (ue s ω)) (y s ω) (xe s ω - y s ω)
            - (1 / 2 : ℝ) • d2 (H (ue s ω)) (y s ω) (xe s ω - y s ω)‖
          + C * ‖xe s ω - y s ω - Y1 s ω‖ * (‖xe s ω - y s ω‖ + ‖Y1 s ω‖)) ^ (2 * 1) ∂P
        ≤ A1 := by
    intro H hH hHor s hs
    have hpt := fun ω => f1_bound hH hη0.le hR0 hS0 hε (hRS H hHor) (ue s ω) _ (hueb s ω)
      (y s ω) (xe s ω) (Y1 s ω)
    refine int_bound' (by intro ω; positivity)
      (prog_meas (R2e_prog hH hy hue hxe hY1) s) hpt ?_ ?_
    · exact (int_lin5 (mZ4 s hs).1 (mZ8 s hs).1 (hSM s hs).1 (mW4 s hs).1 (mY4 s hs).1
        (hZ4 s hs) (hZ8 s hs) (hSM s hs).2 (hW4 s hs) (hY4 s hs) (by positivity) (by positivity)
        (by positivity) (by positivity) (by positivity)).1
    · exact (int_lin5 (mZ4 s hs).1 (mZ8 s hs).1 (hSM s hs).1 (mW4 s hs).1 (mY4 s hs).1
        (hZ4 s hs) (hZ8 s hs) (hSM s hs).2 (hW4 s hs) (hY4 s hs) (by positivity) (by positivity)
        (by positivity) (by positivity) (by positivity)).2.trans (le_of_eq hA1.symm)
  have hm2 : ∀ (H : (Fin k → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)), Good C H → ∀ s ≤ T,
      Integrable (fun ω => (‖(jac (H (ue s ω)) (y s ω) - jac (H (u s ω)) (y s ω))
              *ᵥ (xe s ω - y s ω - Y1 s ω)‖
          + ‖d2 (H (ue s ω)) (y s ω) (xe s ω - y s ω)
              - d2 (H (u s ω)) (y s ω) (xe s ω - y s ω)‖) ^ (2 * 1)) P ∧
      ∫ ω, (‖(jac (H (ue s ω)) (y s ω) - jac (H (u s ω)) (y s ω))
              *ᵥ (xe s ω - y s ω - Y1 s ω)‖
          + ‖d2 (H (ue s ω)) (y s ω) (xe s ω - y s ω)
              - d2 (H (u s ω)) (y s ω) (xe s ω - y s ω)‖) ^ (2 * 1) ∂P ≤ A2 := by
    intro H hH s hs
    have hpt := fun ω => f2_bound hH (u s ω) (ue s ω) (y s ω) (xe s ω - y s ω)
      (xe s ω - y s ω - Y1 s ω)
    have hmeas := prog_meas (P := P) (prog_add2 (djac_prog hH hy hu hue hWp).norm
      (dd2_prog hH hy hu hue hZp).norm) s
    have hl := int_lin2 (c1 := 8 * C ^ 2) (c2 := 8 * C ^ 2) (mW2 s hs).1 (mZ4 s hs).1
      (hW2 s hs) (hZ4 s hs) (by positivity) (by positivity)
    exact int_bound' (by intro ω; positivity) hmeas hpt hl.1 (hl.2.trans (le_of_eq hA2.symm))
  have hspike : ∀ (H : (Fin k → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) s ω,
      ¬ (τ ≤ s ∧ (s : ℝ) ≤ τ + ε) →
        ‖(jac (H (ue s ω)) (y s ω) - jac (H (u s ω)) (y s ω)) *ᵥ (xe s ω - y s ω - Y1 s ω)‖
          + ‖d2 (H (ue s ω)) (y s ω) (xe s ω - y s ω)
              - d2 (H (u s ω)) (y s ω) (xe s ω - y s ω)‖ = 0 := by
    intro H s ω hs
    rw [hueoff s ω hs, sub_self, Matrix.zero_mulVec, norm_zero, sub_self, norm_zero, add_zero]
  have h := hK τ ε hε X a c
    (fun s ω => ‖F (ue s ω) (xe s ω) - F (ue s ω) (y s ω)
            - fderiv ℝ (F (ue s ω)) (y s ω) (xe s ω - y s ω)
            - (1 / 2 : ℝ) • d2 (F (ue s ω)) (y s ω) (xe s ω - y s ω)‖
          + C * ‖xe s ω - y s ω - Y1 s ω‖ * (‖xe s ω - y s ω‖ + ‖Y1 s ω‖))
    (fun s ω => ‖(jac (F (ue s ω)) (y s ω) - jac (F (u s ω)) (y s ω))
              *ᵥ (xe s ω - y s ω - Y1 s ω)‖
          + ‖d2 (F (ue s ω)) (y s ω) (xe s ω - y s ω)
              - d2 (F (u s ω)) (y s ω) (xe s ω - y s ω)‖)
    (fun j s ω => ‖G j (ue s ω) (xe s ω) - G j (ue s ω) (y s ω)
            - fderiv ℝ (G j (ue s ω)) (y s ω) (xe s ω - y s ω)
            - (1 / 2 : ℝ) • d2 (G j (ue s ω)) (y s ω) (xe s ω - y s ω)‖
          + C * ‖xe s ω - y s ω - Y1 s ω‖ * (‖xe s ω - y s ω‖ + ‖Y1 s ω‖))
    (fun j s ω => ‖(jac (G j (ue s ω)) (y s ω) - jac (G j (u s ω)) (y s ω))
              *ᵥ (xe s ω - y s ω - Y1 s ω)‖
          + ‖d2 (G j (ue s ω)) (y s ω) (xe s ω - y s ω)
              - d2 (G j (u s ω)) (y s ω) (xe s ω - y s ω)‖)
    A1 A2 A1 A2 hX (hXm (2 * 1)) (R2e_prog hF hy hue hxe hY1)
    (prog_add2 (djac_prog hF hy hu hue hWp).norm (dd2_prog hF hy hu hue hZp).norm)
    (fun j => R2e_prog (hG j) hy hue hxe hY1)
    (fun j => prog_add2 (djac_prog (hG j) hy hu hue hWp).norm (dd2_prog (hG j) hy hu hue hZp).norm)
    (fun _ _ => by positivity) (fun _ _ => by positivity) (fun _ _ _ => by positivity)
    (fun _ _ _ => by positivity) (fun s ω hs => hspike F s ω hs)
    (fun j s ω hs => hspike (G j) s ω hs) ha hc hA10 hA20 hA10 hA20
    (hm1 F hF (Or.inl rfl)) (hm2 F hF) (fun j => hm1 (G j) (hG j) (Or.inr ⟨j, rfl⟩))
    (fun j => hm2 (G j) (hG j)) t ht
  refine h.trans ?_
  exact final_alg hK0 hC hS0 hKZ4 hKZ8 hKW2 hKW4 hKY4 hSM0 hε hε1 hη0 hη1 hη2 hδ0 hεQ hA1 hA2
end Stages4

section Assembly

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {cp : ControlProblem n k d}

theorem good_of_h3 (h3 : Assumption3 cp) : ∃ C : ℝ, Good C (fun v x => cp.g x v) ∧
    ∀ j, Good C (fun v x => cp.σ j x v) := by
  obtain ⟨C, hC⟩ := h3.bounds
  exact ⟨C, ⟨h3.g_c2, h3.g_cont, h3.gx_cont, h3.gxx_cont, fun v x => (hC x v).1,
    fun v x => (hC x v).2.1, fun v x => (hC x v).2.2.2.2.2.2.1⟩, fun j => ⟨h3.σ_c2 j,
    h3.σ_cont j, h3.σx_cont j, h3.σxx_cont j, fun v x => (hC x v).2.2.1 j,
    fun v x => (hC x v).2.2.2.1 j, fun v x => (hC x v).2.2.2.2.2.2.2.1 j⟩⟩

theorem adm_allMom {𝓕 : Filtration ℝ≥0 mΩ} {w : ℝ≥0 → Ω → Fin k → ℝ}
    (hw : IsAdmissible cp 𝓕 P w) : AllMom P cp.T w := by
  intro m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · unfold MomBdd
    refine lt_of_le_of_lt (b := 1) (iSup₂_le fun t _ => ?_) ENNReal.one_lt_top
    simp
  · exact hw.2.2 m hm

theorem pert_off (u : ℝ≥0 → Ω → Fin k → ℝ) (D : Set (ℝ≥0 × Ω)) (τ : ℝ≥0) (ε : ℝ)
    (v0 : Fin k → ℝ) (s : ℝ≥0) (ω : Ω) (hs : ¬ (τ ≤ s ∧ (s : ℝ) ≤ τ + ε)) :
    perturb u D τ ε v0 s ω = u s ω := by
  simp only [perturb]
  split_ifs with h
  · exact absurd ⟨h.1, h.2.1⟩ hs
  · rfl

theorem pert_norm (u : ℝ≥0 → Ω → Fin k → ℝ) (D : Set (ℝ≥0 × Ω)) (τ : ℝ≥0) (ε : ℝ)
    (v0 : Fin k → ℝ) (s : ℝ≥0) (ω : Ω) : ‖perturb u D τ ε v0 s ω‖ ≤ ‖v0‖ + ‖u s ω‖ := by
  simp only [perturb]
  split_ifs
  · exact le_add_of_nonneg_right (norm_nonneg _)
  · exact le_add_of_nonneg_left (norm_nonneg _)

theorem momBdd_sq {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0} {m : ℕ}
    {x : ℝ≥0 → Ω → E} (h : MomBdd P T (2 * m) x) :
    MomBdd P T m (fun s ω => ‖x s ω‖ ^ 2) := by
  unfold MomBdd at *
  have e : ∀ s ω, ‖‖x s ω‖ ^ 2‖ₑ ^ m = ‖x s ω‖ₑ ^ (2 * m) := by
    intro s ω
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (by positivity),
      ENNReal.ofReal_pow (norm_nonneg _), ← pow_mul]
  simp only [e]
  exact h

variable {C : ℝ} {F : (Fin k → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}

theorem lip1 (hB : IsStdBrownian P B) (hF : Good C F) {T : ℝ≥0} {y : ℝ≥0 → Ω → Fin n → ℝ}
    {u ue : ℝ≥0 → Ω → Fin k → ℝ} (hy : IsStronglyProgressive (brownianFiltration hB) y)
    (hu : IsStronglyProgressive (brownianFiltration hB) u)
    (hue : IsStronglyProgressive (brownianFiltration hB) ue) (hym : AllMom P T y)
    (hum : AllMom P T u) (v0 : Fin k → ℝ) (hueb : ∀ s ω, ‖ue s ω‖ ≤ ‖v0‖ + ‖u s ω‖) :
    LipCoeff (brownianFiltration hB) P T (fun s ω z => jac (F (u s ω)) (y s ω) *ᵥ z
      + (F (ue s ω) (y s ω) - F (u s ω) (y s ω))) C := by
  have hC := hF.C0
  have hprog : ∀ z, IsStronglyProgressive (brownianFiltration hB) (fun s ω =>
      jac (F (u s ω)) (y s ω) *ᵥ z + (F (ue s ω) (y s ω) - F (u s ω) (y s ω))) := by
    intro z
    have e : (fun s ω => jac (F (u s ω)) (y s ω) *ᵥ z + (F (ue s ω) (y s ω) - F (u s ω) (y s ω)))
        = fun s ω => fderiv ℝ (F (u s ω)) (y s ω) z + (F (ue s ω) (y s ω) - F (u s ω) (y s ω)) := by
      funext s ω; rw [jac_mulVec]
    rw [e]
    have hc : Continuous (fun q : (Fin n → ℝ) × (Fin k → ℝ) => fderiv ℝ (F q.2) q.1 z) :=
      hF.cont_d1.comp (by fun_prop : Continuous fun q : (Fin n → ℝ) × (Fin k → ℝ) => (q, z))
    have h1 := prog_comp hc (prog_pair hy hu)
    dsimp only at h1
    exact prog_add2 h1 (dF_prog hF hy hu hue)
  refine ⟨hprog, fun s ω x x' => ?_, ?_⟩
  · rw [add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]
    exact hF.jac_le _ _ _
  · have hw : ∀ m : ℕ, MomBdd P T m (fun s ω => (y s ω, u s ω)) := fun m =>
      momBdd_le2 (prog_meas hy) (hym m) (hum m) (fun t ω => by
        rw [Prod.norm_def]
        exact max_le (le_add_of_nonneg_right (norm_nonneg _))
          (le_add_of_nonneg_left (norm_nonneg _)))
    refine v_growth_allLmF (hprog 0) hw (C * (6 + ‖v0‖)) (by positivity) (fun s ω => ?_)
    rw [Matrix.mulVec_zero, zero_add]
    refine (hF.dF_le _ _ _).trans ?_
    have h1 := hueb s ω
    have h2 : ‖y s ω‖ ≤ ‖(y s ω, u s ω)‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have h3 : ‖u s ω‖ ≤ ‖(y s ω, u s ω)‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    have h4 : 2 + 2 * ‖y s ω‖ + ‖ue s ω‖ + ‖u s ω‖ ≤ (6 + ‖v0‖) * (1 + ‖(y s ω, u s ω)‖) := by
      nlinarith [norm_nonneg v0, norm_nonneg (y s ω, u s ω)]
    calc C * (2 + 2 * ‖y s ω‖ + ‖ue s ω‖ + ‖u s ω‖)
        ≤ C * ((6 + ‖v0‖) * (1 + ‖(y s ω, u s ω)‖)) := mul_le_mul_of_nonneg_left h4 hC
      _ = C * (6 + ‖v0‖) * (1 + ‖(y s ω, u s ω)‖) := by ring

theorem lip2 (hB : IsStdBrownian P B) (hF : Good C F) {T : ℝ≥0} {y y1 : ℝ≥0 → Ω → Fin n → ℝ}
    {u ue : ℝ≥0 → Ω → Fin k → ℝ} (hy : IsStronglyProgressive (brownianFiltration hB) y)
    (hu : IsStronglyProgressive (brownianFiltration hB) u)
    (hue : IsStronglyProgressive (brownianFiltration hB) ue)
    (hy1 : IsStronglyProgressive (brownianFiltration hB) y1) (hy1m : AllMom P T y1) :
    LipCoeff (brownianFiltration hB) P T (fun s ω z => jac (F (u s ω)) (y s ω) *ᵥ z
      + (1 / 2 : ℝ) • d2 (F (u s ω)) (y s ω) (y1 s ω)
      + (jac (F (ue s ω)) (y s ω) - jac (F (u s ω)) (y s ω)) *ᵥ y1 s ω) C := by
  have hC := hF.C0
  have hprog : ∀ z, IsStronglyProgressive (brownianFiltration hB) (fun s ω =>
      jac (F (u s ω)) (y s ω) *ᵥ z + (1 / 2 : ℝ) • d2 (F (u s ω)) (y s ω) (y1 s ω)
      + (jac (F (ue s ω)) (y s ω) - jac (F (u s ω)) (y s ω)) *ᵥ y1 s ω) := by
    intro z
    have e : (fun s ω => jac (F (u s ω)) (y s ω) *ᵥ z
        + (1 / 2 : ℝ) • d2 (F (u s ω)) (y s ω) (y1 s ω)
        + (jac (F (ue s ω)) (y s ω) - jac (F (u s ω)) (y s ω)) *ᵥ y1 s ω)
        = fun s ω => fderiv ℝ (F (u s ω)) (y s ω) z
          + (1 / 2 : ℝ) • d2 (F (u s ω)) (y s ω) (y1 s ω)
          + (jac (F (ue s ω)) (y s ω) - jac (F (u s ω)) (y s ω)) *ᵥ y1 s ω := by
      funext s ω; rw [jac_mulVec]
    rw [e]
    have hc : Continuous (fun q : (Fin n → ℝ) × (Fin k → ℝ) => fderiv ℝ (F q.2) q.1 z) :=
      hF.cont_d1.comp (by fun_prop : Continuous fun q : (Fin n → ℝ) × (Fin k → ℝ) => (q, z))
    have h1 := prog_comp hc (prog_pair hy hu)
    dsimp only at h1
    have hd : Continuous (fun q : (Fin n → ℝ) × (Fin k → ℝ) × (Fin n → ℝ) =>
        d2 (F q.2.1) q.1 q.2.2) :=
      hF.cont_d2.comp (by fun_prop : Continuous fun q : (Fin n → ℝ) × (Fin k → ℝ) ×
        (Fin n → ℝ) => ((q.1, q.2.1), q.2.2))
    have hc2 : Continuous (fun q : (Fin n → ℝ) × (Fin k → ℝ) × (Fin n → ℝ) =>
        (1 / 2 : ℝ) • d2 (F q.2.1) q.1 q.2.2) := (continuous_const_smul (1 / 2 : ℝ)).comp hd
    have h2 := prog_comp hc2 (prog_pair hy (prog_pair hu hy1))
    dsimp only at h2
    exact prog_add2 (prog_add2 h1 h2) (djac_prog hF hy hu hue hy1)
  refine ⟨hprog, fun s ω x x' => ?_, ?_⟩
  · rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]
    exact hF.jac_le _ _ _
  · have hw : ∀ m : ℕ, MomBdd P T m (fun s ω => ‖y1 s ω‖ ^ 2 + ‖y1 s ω‖) := fun m =>
      momBdd_le2 (g1 := fun s ω => ‖y1 s ω‖ ^ 2) (g2 := y1)
        (prog_meas (prog_comp (by fun_prop : Continuous fun z : Fin n → ℝ => ‖z‖ ^ 2) hy1))
        (momBdd_sq (hy1m (2 * m))) (hy1m m) (fun t ω => by
          rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)])
    refine v_growth_allLmF (hprog 0) hw (2 * C) (by positivity) (fun s ω => ?_)
    have h1 := hF.a2_le (u s ω) (ue s ω) (y s ω) (y1 s ω) 0
    have h2 := hF.djac_le (u s ω) (ue s ω) (y s ω) (y1 s ω)
    rw [norm_zero, mul_zero, zero_add] at h1
    rw [Real.norm_of_nonneg (by positivity)]
    have h3 : 0 ≤ C * ‖y1 s ω‖ := by positivity
    have h4 : 0 ≤ C * ‖y1 s ω‖ ^ 2 := by positivity
    nlinarith

end Assembly

section Main

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {cp : ControlProblem n k d}
  {y : ℝ≥0 → Ω → Fin n → ℝ} {u : ℝ≥0 → Ω → Fin k → ℝ}
  {D : Set (ℝ≥0 × Ω)} {v0 : Fin k → ℝ}

theorem main (hB : IsStdBrownian P B) (h3 : Assumption3 cp)
    (hu : IsAdmissible cp (brownianFiltration hB) P u)
    (hy : SolvesState cp (brownianFiltration hB) P B u y)
    (hv0 : v0 ∈ cp.U) (hD : ProgSet (brownianFiltration hB) D) (τ : ℝ≥0)
    (xε : ℝ → ℝ≥0 → Ω → Fin n → ℝ)
    (hxε : ∀ ε > 0, SolvesState cp (brownianFiltration hB) P B (perturb u D τ ε v0) (xε ε)) :
    ∃ y1 y2, VarData cp (brownianFiltration hB) P B y u D τ v0 xε y1 y2 := by
  obtain ⟨C, hF, hG⟩ := good_of_h3 h3
  have hC := hF.C0
  have hyp : IsStronglyProgressive (brownianFiltration hB) y := hy.1
  have hym : AllMom P cp.T y := state_allMom hB h3 hu hy
  have hup : IsStronglyProgressive (brownianFiltration hB) u := hu.1
  have hum : AllMom P cp.T u := adm_allMom hu
  have hue : ∀ ε, IsStronglyProgressive (brownianFiltration hB) (perturb u D τ ε v0) :=
    fun ε => (perturb_admissible hu hv0 hD τ ε).1
  have hex1 : ∀ ε : ℝ, ∃ Y : ℝ≥0 → Ω → Fin n → ℝ,
      SolvesFirstVariation cp (brownianFiltration hB) P B y u (perturb u D τ ε v0) Y ∧
        AllMom P cp.T Y := fun ε =>
    sde_exists hB 0 (lip1 (F := fun v x => cp.g x v) hB hF hyp hup (hue ε) hym hum v0
      (pert_norm u D τ ε v0))
      (fun j => lip1 (F := fun v x => cp.σ j x v) hB (hG j) hyp hup (hue ε) hym hum v0
        (pert_norm u D τ ε v0))
  choose y1 hy1 hy1m using hex1
  have hy1p : ∀ ε, IsStronglyProgressive (brownianFiltration hB) (y1 ε) := fun ε => (hy1 ε).1
  have hex2 : ∀ ε : ℝ, ∃ Y : ℝ≥0 → Ω → Fin n → ℝ,
      SolvesSecondVariation cp (brownianFiltration hB) P B y u (perturb u D τ ε v0) (y1 ε) Y ∧
        AllMom P cp.T Y := fun ε =>
    sde_exists hB 0 (lip2 (F := fun v x => cp.g x v) hB hF hyp hup (hue ε) (hy1p ε) (hy1m ε))
      (fun j => lip2 (F := fun v x => cp.σ j x v) hB (hG j) hyp hup (hue ε) (hy1p ε) (hy1m ε))
  choose y2 hy2 hy2m using hex2
  have hxm : ∀ ε > 0, AllMom P cp.T (xε ε) := fun ε hε =>
    state_allMom hB h3 (perturb_admissible hu hv0 hD τ ε) (hxε ε hε)

  have hxI : ∀ ε > 0, IsItoProcess (brownianFiltration hB) P cp.T B cp.x₀
      (fun s ω => cp.g (xε ε s ω) (perturb u D τ ε v0 s ω))
      (fun j s ω => cp.σ j (xε ε s ω) (perturb u D τ ε v0 s ω)) (xε ε) := fun ε hε => hxε ε hε
  have hyI : IsItoProcess (brownianFiltration hB) P cp.T B cp.x₀
      (fun s ω => cp.g (y s ω) (u s ω)) (fun j s ω => cp.σ j (y s ω) (u s ω)) y := hy
  have hy1I : ∀ ε, IsItoProcess (brownianFiltration hB) P cp.T B 0
      (fun s ω => gX cp (y s ω) (u s ω) *ᵥ y1 ε s ω
          + (cp.g (y s ω) (perturb u D τ ε v0 s ω) - cp.g (y s ω) (u s ω)))
      (fun j s ω => σX cp j (y s ω) (u s ω) *ᵥ y1 ε s ω
          + (cp.σ j (y s ω) (perturb u D τ ε v0 s ω) - cp.σ j (y s ω) (u s ω))) (y1 ε) :=
    fun ε => hy1 ε
  have hy2I : ∀ ε, IsItoProcess (brownianFiltration hB) P cp.T B 0
      (fun s ω => gX cp (y s ω) (u s ω) *ᵥ y2 ε s ω
          + (1 / 2 : ℝ) • d2 (fun x => cp.g x (u s ω)) (y s ω) (y1 ε s ω)
          + (gX cp (y s ω) (perturb u D τ ε v0 s ω) - gX cp (y s ω) (u s ω)) *ᵥ y1 ε s ω)
      (fun j s ω => σX cp j (y s ω) (u s ω) *ᵥ y2 ε s ω
          + (1 / 2 : ℝ) • d2 (fun x => cp.σ j x (u s ω)) (y s ω) (y1 ε s ω)
          + (σX cp j (y s ω) (perturb u D τ ε v0 s ω) - σX cp j (y s ω) (u s ω)) *ᵥ y1 ε s ω)
      (y2 ε) := fun ε => hy2 ε
  have hz : ∀ ε > 0, IsItoProcess (brownianFiltration hB) P cp.T B 0
      (fun s ω => cp.g (xε ε s ω) (perturb u D τ ε v0 s ω) - cp.g (y s ω) (u s ω))
      (fun j s ω => cp.σ j (xε ε s ω) (perturb u D τ ε v0 s ω) - cp.σ j (y s ω) (u s ω))
      (fun s ω => xε ε s ω - y s ω) := by
    intro ε hε
    have h := itoProc_sub hB (hxI ε hε) hyI
    rw [sub_self] at h
    exact h
  have hzp : ∀ ε > 0, IsStronglyProgressive (brownianFiltration hB) (fun s ω => xε ε s ω - y s ω) :=
    fun ε hε => (hz ε hε).1
  have hzm : ∀ ε > 0, AllMom P cp.T (fun s ω => xε ε s ω - y s ω) := fun ε hε =>
    allMom_sub (hxε ε hε).1 (hxm ε hε) hym
  have hw : ∀ ε > 0, IsItoProcess (brownianFiltration hB) P cp.T B 0
      (fun s ω => (cp.g (xε ε s ω) (perturb u D τ ε v0 s ω) - cp.g (y s ω) (u s ω))
        - (gX cp (y s ω) (u s ω) *ᵥ y1 ε s ω
          + (cp.g (y s ω) (perturb u D τ ε v0 s ω) - cp.g (y s ω) (u s ω))))
      (fun j s ω => (cp.σ j (xε ε s ω) (perturb u D τ ε v0 s ω) - cp.σ j (y s ω) (u s ω))
        - (σX cp j (y s ω) (u s ω) *ᵥ y1 ε s ω
          + (cp.σ j (y s ω) (perturb u D τ ε v0 s ω) - cp.σ j (y s ω) (u s ω))))
      (fun s ω => xε ε s ω - y s ω - y1 ε s ω) := by
    intro ε hε
    have h := itoProc_sub hB (hz ε hε) (hy1I ε)
    rw [sub_self] at h
    exact h
  have hwm : ∀ ε > 0, AllMom P cp.T (fun s ω => xε ε s ω - y s ω - y1 ε s ω) := fun ε hε =>
    allMom_sub (hzp ε hε) (hzm ε hε) (hy1m ε)
  have hr : ∀ ε > 0, IsItoProcess (brownianFiltration hB) P cp.T B 0
      (fun s ω => ((cp.g (xε ε s ω) (perturb u D τ ε v0 s ω) - cp.g (y s ω) (u s ω))
        - (gX cp (y s ω) (u s ω) *ᵥ y1 ε s ω
          + (cp.g (y s ω) (perturb u D τ ε v0 s ω) - cp.g (y s ω) (u s ω))))
        - (gX cp (y s ω) (u s ω) *ᵥ y2 ε s ω
          + (1 / 2 : ℝ) • d2 (fun x => cp.g x (u s ω)) (y s ω) (y1 ε s ω)
          + (gX cp (y s ω) (perturb u D τ ε v0 s ω) - gX cp (y s ω) (u s ω)) *ᵥ y1 ε s ω))
      (fun j s ω => ((cp.σ j (xε ε s ω) (perturb u D τ ε v0 s ω) - cp.σ j (y s ω) (u s ω))
        - (σX cp j (y s ω) (u s ω) *ᵥ y1 ε s ω
          + (cp.σ j (y s ω) (perturb u D τ ε v0 s ω) - cp.σ j (y s ω) (u s ω))))
        - (σX cp j (y s ω) (u s ω) *ᵥ y2 ε s ω
          + (1 / 2 : ℝ) • d2 (fun x => cp.σ j x (u s ω)) (y s ω) (y1 ε s ω)
          + (σX cp j (y s ω) (perturb u D τ ε v0 s ω) - σX cp j (y s ω) (u s ω)) *ᵥ y1 ε s ω))
      (fun s ω => xε ε s ω - y s ω - y1 ε s ω - y2 ε s ω) := by
    intro ε hε
    have h := itoProc_sub hB (hw ε hε) (hy2I ε)
    rw [sub_self] at h
    exact h
  have hrm : ∀ ε > 0, AllMom P cp.T (fun s ω => xε ε s ω - y s ω - y1 ε s ω - y2 ε s ω) :=
    fun ε hε => allMom_sub (prog_sub2 (hzp ε hε) (hy1p ε)) (hwm ε hε) (hy2m ε)

  choose K1 hK10 hK1 using fun q (hq : 1 ≤ q) =>
    stage1 hB hF hG hyp hup hym hum v0 q hq
  choose K2 hK20 hK2 using fun q (hq : 1 ≤ q) =>
    stage2 hB hF hG hyp hup q hq (hK10 q hq) (hK10 (2 * q) (by omega))

  have bz : ∀ q (hq : 1 ≤ q), ∀ ε > 0, ε ≤ 1 → ∀ t ≤ cp.T,
      ∫ ω, ‖xε ε t ω - y t ω‖ ^ (2 * q) ∂P ≤ K1 q hq * ε ^ q := fun q hq ε hε hε1 =>
    hK1 q hq τ ε hε hε1 (perturb u D τ ε v0) _ _ _ (hue ε) (pert_norm u D τ ε v0)
      (pert_off u D τ ε v0) (hz ε hε) (hzm ε hε)
      (fun s ω => hF.az_le (u s ω) (perturb u D τ ε v0 s ω) (y s ω) (xε ε s ω))
      (fun j s ω => (hG j).az_le (u s ω) (perturb u D τ ε v0 s ω) (y s ω) (xε ε s ω))
  have b1 : ∀ q (hq : 1 ≤ q), ∀ ε > 0, ε ≤ 1 → ∀ t ≤ cp.T,
      ∫ ω, ‖y1 ε t ω‖ ^ (2 * q) ∂P ≤ K1 q hq * ε ^ q := fun q hq ε hε hε1 =>
    hK1 q hq τ ε hε hε1 (perturb u D τ ε v0) _ _ _ (hue ε) (pert_norm u D τ ε v0)
      (pert_off u D τ ε v0) (hy1I ε) (hy1m ε)
      (fun s ω => hF.a1_le (u s ω) (perturb u D τ ε v0 s ω) (y s ω) (y1 ε s ω))
      (fun j s ω => (hG j).a1_le (u s ω) (perturb u D τ ε v0 s ω) (y s ω) (y1 ε s ω))

  have bw : ∀ q (hq : 1 ≤ q), ∀ ε > 0, ε ≤ 1 → ∀ t ≤ cp.T,
      ∫ ω, ‖xε ε t ω - y t ω - y1 ε t ω‖ ^ (2 * q) ∂P ≤ K2 q hq * ε ^ (2 * q) :=
    fun q hq ε hε hε1 =>
    hK2 q hq τ ε hε hε1 (perturb u D τ ε v0) _ _ _ _ (hue ε) (pert_off u D τ ε v0) (hzp ε hε)
      (hzm ε hε) (bz q hq ε hε hε1) (bz (2 * q) (by omega) ε hε hε1) (hw ε hε) (hwm ε hε)
      (fun s ω => hF.aw_le (u s ω) (perturb u D τ ε v0 s ω) (y s ω) (xε ε s ω) (y1 ε s ω))
      (fun j s ω => (hG j).aw_le (u s ω) (perturb u D τ ε v0 s ω) (y s ω) (xε ε s ω) (y1 ε s ω))
  have b2 : ∀ q (hq : 1 ≤ q), ∀ ε > 0, ε ≤ 1 → ∀ t ≤ cp.T,
      ∫ ω, ‖y2 ε t ω‖ ^ (2 * q) ∂P ≤ K2 q hq * ε ^ (2 * q) :=
    fun q hq ε hε hε1 =>
    hK2 q hq τ ε hε hε1 (perturb u D τ ε v0) _ _ _ _ (hue ε) (pert_off u D τ ε v0) (hy1p ε)
      (hy1m ε) (b1 q hq ε hε hε1) (b1 (2 * q) (by omega) ε hε hε1) (hy2I ε) (hy2m ε)
      (fun s ω => hF.a2_le (u s ω) (perturb u D τ ε v0 s ω) (y s ω) (y1 ε s ω) (y2 ε s ω))
      (fun j s ω => (hG j).a2_le (u s ω) (perturb u D τ ε v0 s ω) (y s ω) (y1 ε s ω) (y2 ε s ω))
  refine ⟨y1, y2, ⟨hxε, fun ε _ => hy1 ε, fun ε _ => hy2 ε, fun ε _ => hy1m ε,
    fun ε _ => hy2m ε, hxm, ?_, ?_⟩⟩
  · intro m
    by_cases hm : 1 ≤ m
    · refine ⟨max (K1 m hm) (K2 m hm), fun ε hε hε1 t ht => ⟨?_, ?_, ?_⟩⟩
      · refine (b1 m hm ε hε hε1 t ht).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · refine (b2 m hm ε hε hε1 t ht).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · refine (bz m hm ε hε hε1 t ht).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · have hm0 : m = 0 := by omega
      subst hm0
      refine ⟨1, fun ε hε hε1 t ht => ⟨?_, ?_, ?_⟩⟩ <;> simp
  · intro δ hδ
    obtain ⟨ε0, hε0, h3'⟩ := stage3 hB hF hG hyp hup hym hum v0 (hK10 2 (by norm_num))
      (hK10 4 (by norm_num)) (hK20 1 le_rfl) (hK20 2 (by norm_num)) (hK10 2 (by norm_num)) δ hδ
    filter_upwards [Ioo_mem_nhdsGT (lt_min hε0 one_pos)] with ε hε
    have hε0' : 0 < ε := hε.1
    have hεε0 : ε ≤ ε0 := hε.2.le.trans (min_le_left _ _)
    have hε1 : ε ≤ 1 := hε.2.le.trans (min_le_right _ _)
    exact h3' τ ε hε0' hεε0 (perturb u D τ ε v0) (xε ε) (y1 ε) _ _ _ (hue ε)
      (pert_norm u D τ ε v0) (pert_off u D τ ε v0) (hxε ε hε0').1 (hy1p ε) (hzm ε hε0')
      (hwm ε hε0') (hy1m ε) (bz 2 (by norm_num) ε hε0' hε1) (bz 4 (by norm_num) ε hε0' hε1)
      (bw 1 le_rfl ε hε0' hε1) (bw 2 (by norm_num) ε hε0' hε1) (b1 2 (by norm_num) ε hε0' hε1)
      (hr ε hε0') (hrm ε hε0')
      (fun s ω => hF.ar_le (u s ω) (perturb u D τ ε v0 s ω) (y s ω) (xε ε s ω) (y1 ε s ω)
        (y2 ε s ω))
      (fun j s ω => (hG j).ar_le (u s ω) (perturb u D τ ε v0 s ω) (y s ω) (xε ε s ω) (y1 ε s ω)
        (y2 ε s ω))

end Main

end Peng1990.SMP.Var

namespace Peng1990.SMP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {cp : ControlProblem n k d}
  {y : ℝ≥0 → Ω → Fin n → ℝ} {u : ℝ≥0 → Ω → Fin k → ℝ}
  {D : Set (ℝ≥0 × Ω)} {v0 : Fin k → ℝ}

theorem variational_data (hB : IsStdBrownian P B) (h3 : Assumption3 cp)
    (hu : IsAdmissible cp (brownianFiltration hB) P u)
    (hy : SolvesState cp (brownianFiltration hB) P B u y)
    (hv0 : v0 ∈ cp.U) (hD : ProgSet (brownianFiltration hB) D) (τ : ℝ≥0) (hτ : τ < cp.T)
    (xε : ℝ → ℝ≥0 → Ω → Fin n → ℝ)
    (hxε : ∀ ε > 0, SolvesState cp (brownianFiltration hB) P B (perturb u D τ ε v0) (xε ε)) :
    ∃ y1 y2, VarData cp (brownianFiltration hB) P B y u D τ v0 xε y1 y2 :=
  Var.main hB h3 hu hy hv0 hD τ xε hxε

end Peng1990.SMP
end

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {cp : Peng1990.SMP.ControlProblem n k d} {y : ℝ≥0 → Ω → Fin n → ℝ}
  {u : ℝ≥0 → Ω → Fin k → ℝ} {D : Set (ℝ≥0 × Ω)} {v0 : Fin k → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B)
  (h3 : Peng1990.SMP.Assumption3 cp) (hu : Peng1990.SMP.IsAdmissible cp (Peng1990.SMP.brownianFiltration hB) P u)
  (hy : Peng1990.SMP.SolvesState cp (Peng1990.SMP.brownianFiltration hB) P B u y) (hv0 : v0 ∈ cp.U)
  (hD : Peng1990.SMP.ProgSet (Peng1990.SMP.brownianFiltration hB) D) (τ : ℝ≥0) (hτ : τ < cp.T)
  (xε : ℝ → ℝ≥0 → Ω → Fin n → ℝ)
  (hxε :
    ∀ ε > 0,
      Peng1990.SMP.SolvesState cp (Peng1990.SMP.brownianFiltration hB) P B (Peng1990.SMP.perturb u D τ ε v0) (xε ε)) :
    ∃ y1 y2, VarData cp (brownianFiltration hB) P B y u D τ v0 xε y1 y2 := by
  apply Peng1990.SMP.variational_data <;> assumption

