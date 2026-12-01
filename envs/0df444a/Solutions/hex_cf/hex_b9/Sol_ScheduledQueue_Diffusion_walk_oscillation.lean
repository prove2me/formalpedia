-- Prove2me | solution 1 for ScheduledQueue.Diffusion.walk_oscillation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:38:12.584152+00:00
-- url     : https://prove2.me/submissions/33e90ae9-2bf3-48c2-b042-83dd036a7ec2

import Mathlib

set_option autoImplicit false

section part_k2
/-! Random-walk tools for TightPrim (755ffe80): fourth moments of sums of independent centred
bounded variables, and Etemadi's maximal inequality. -/

namespace SQRW

open MeasureTheory ProbabilityTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma int_of_bdd {f : Ω → ℝ} (B : ℝ) (hf : Measurable f) (hB : ∀ ω, |f ω| ≤ B) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hB ω)

/-- second and fourth moments of a sum of independent centred bounded variables. -/
lemma moments (Y : ℕ → Ω → ℝ) (hind : iIndepFun Y μ) (hmeas : ∀ i, Measurable (Y i))
    (C : ℝ) (hb : ∀ i ω, |Y i ω| ≤ C) (h0 : ∀ i, ∫ ω, Y i ω ∂μ = 0)
    (σ2 M4 : ℝ) (h2 : ∀ i, ∫ ω, Y i ω ^ 2 ∂μ ≤ σ2) (h4 : ∀ i, ∫ ω, Y i ω ^ 4 ∂μ ≤ M4)
    (j : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range j, Y i ω) ^ 2 ∂μ ≤ j * σ2 ∧
    ∫ ω, (∑ i ∈ Finset.range j, Y i ω) ^ 4 ∂μ ≤ 3 * j ^ 2 * σ2 ^ 2 + j * M4 := by
  have hσ : 0 ≤ σ2 := (integral_nonneg fun ω => sq_nonneg (Y 0 ω)).trans (h2 0)
  induction j with
  | zero => simp [hσ]
  | succ j ih =>
    set T : Ω → ℝ := fun ω => ∑ i ∈ Finset.range j, Y i ω with hTdef
    have hT : Measurable T := Finset.measurable_sum _ fun i _ => hmeas i
    have hTb : ∀ ω, |T ω| ≤ j * C := by
      intro ω
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => hb i ω).trans ?_
      simp
    have hind' : IndepFun T (Y j) μ := by
      have := hind.indepFun_finsetSum_of_notMem hmeas (s := Finset.range j) (i := j) (by simp)
      convert this using 1
      funext ω; simp [hTdef, Finset.sum_apply]
    have hI : ∀ a b : ℕ, Integrable (fun ω => T ω ^ a * Y j ω ^ b) μ := fun a b =>
      int_of_bdd ((j * C) ^ a * C ^ b) ((hT.pow_const a).mul ((hmeas j).pow_const b))
        fun ω => by
          rw [abs_mul, abs_pow, abs_pow]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hTb ω) a)
            (pow_le_pow_left₀ (abs_nonneg _) (hb j ω) b) (by positivity)
            (pow_nonneg ((abs_nonneg _).trans (hTb ω)) a)
    have hE : ∀ a b : ℕ, ∫ ω, T ω ^ a * Y j ω ^ b ∂μ =
        (∫ ω, T ω ^ a ∂μ) * ∫ ω, Y j ω ^ b ∂μ := fun a b =>
      (hind'.comp (measurable_id.pow_const a) (measurable_id.pow_const b)).integral_mul_eq_mul_integral
        (hT.pow_const a).aestronglyMeasurable ((hmeas j).pow_const b).aestronglyMeasurable
    have hexp : ∀ n : ℕ, ∫ ω, (T ω + Y j ω) ^ n ∂μ = ∑ m ∈ Finset.range (n + 1),
        (∫ ω, T ω ^ m ∂μ) * (∫ ω, Y j ω ^ (n - m) ∂μ) * n.choose m := by
      intro n
      simp_rw [add_pow]
      rw [integral_finsetSum _ fun m _ => (hI m (n - m)).mul_const _]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [integral_mul_const, hE]
    have i1 : ∫ ω, T ω ∂μ = 0 := by
      rw [hTdef, integral_finsetSum _ fun i _ => int_of_bdd C (hmeas i) (hb i)]
      simp [h0]
    have hsum : ∀ ω, ∑ i ∈ Finset.range (j + 1), Y i ω = T ω + Y j ω :=
      fun ω => Finset.sum_range_succ _ _
    simp only [hsum, hexp]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose, zero_add]
    norm_num only [pow_zero, pow_one, integral_const, probReal_univ, smul_eq_mul, mul_one,
      one_mul, zero_mul, i1, h0]
    have hT2 : 0 ≤ ∫ ω, T ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    have hY2 : 0 ≤ ∫ ω, Y j ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    obtain ⟨ih1, ih2⟩ := ih
    change ∫ ω, T ω ^ 2 ∂μ ≤ _ at ih1
    have hm := mul_le_mul ih1 (h2 j) hY2 (by positivity)
    change ∫ ω, T ω ^ 4 ∂μ ≤ _ at ih2
    have h4j := h4 j
    have h2j := h2 j
    push_cast
    constructor <;> nlinarith

/-- partial sums `S_j = ∑_{i<j} Y_i`. -/
noncomputable def psum (Y : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Finset.range j, Y i ω

/-- Etemadi's maximal inequality. -/
lemma etemadi (Y : ℕ → Ω → ℝ) (hind : iIndepFun Y μ) (hmeas : ∀ i, Measurable (Y i))
    (L : ℕ) (x : ℝ) (q : ENNReal)
    (hq : ∀ j ≤ L, μ {ω | x ≤ |psum Y j ω|} ≤ q) :
    μ {ω | ∃ j ≤ L, 3 * x ≤ |psum Y j ω|} ≤ 3 * q := by
  classical
  let F : ∀ j : ℕ, (Finset.range j → ℝ) → (ℕ → ℝ) :=
    fun j v i => if h : i ∈ Finset.range j then v ⟨i, h⟩ else 0
  have hF : ∀ j, Measurable (F j) := fun j => measurable_pi_lambda _ fun i => by
    by_cases h : i ∈ Finset.range j
    · simp only [F, dif_pos h]; exact measurable_pi_apply _
    · simp only [F, dif_neg h]; exact measurable_const
  let V1 : ∀ j, Ω → (Finset.range j → ℝ) := fun j ω i => Y i ω
  have hV1 : ∀ j, Measurable (V1 j) := fun j => measurable_pi_lambda _ fun i => hmeas i
  have hFV : ∀ j ω, ∀ i' ≤ j, ∑ i ∈ Finset.range i', F j (V1 j ω) i = psum Y i' ω := by
    intro j ω i' hi'
    refine Finset.sum_congr rfl fun i hi => ?_
    have : i ∈ Finset.range j := Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hi) hi')
    simp only [F, V1, dif_pos this]
  have hV2 : ∀ j ≤ L, ∀ ω, (∑ i : Finset.Ico j L, Y i ω) = psum Y L ω - psum Y j ω := by
    intro j hj ω
    rw [Finset.sum_coe_sort (Finset.Ico j L) (fun i => Y i ω), psum, psum,
      ← Finset.sum_range_add_sum_Ico _ hj]
    ring
  have hg : ∀ m, Measurable fun y : ℕ → ℝ => |∑ i ∈ Finset.range m, y i| := fun m =>
    continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
  let s : ℕ → Set (ℕ → ℝ) := fun j => {y | 3 * x ≤ |∑ i ∈ Finset.range j, y i| ∧
    ∀ i' ∈ Finset.range j, |∑ i ∈ Finset.range i', y i| < 3 * x}
  have hsm : ∀ j, MeasurableSet (s j) := by
    intro j
    have : s j = {y | 3 * x ≤ |∑ i ∈ Finset.range j, y i|} ∩
        ⋂ i' ∈ Finset.range j, {y | |∑ i ∈ Finset.range i', y i| < 3 * x} := by
      ext y; simp [s]
    rw [this]
    exact (measurableSet_le measurable_const (hg j)).inter
      (Finset.measurableSet_biInter _ fun i' _ => measurableSet_lt (hg i') measurable_const)
  let E : ℕ → Set Ω := fun j => (F j ∘ V1 j) ⁻¹' (s j)
  have hEm : ∀ j, MeasurableSet (E j) := fun j => ((hF j).comp (hV1 j)) (hsm j)
  let D : ℕ → Set Ω := fun j =>
    ((fun v : Finset.Ico j L → ℝ => ∑ i, v i) ∘ (fun ω (i : Finset.Ico j L) => Y i ω)) ⁻¹'
      {r | 2 * x ≤ |r|}
  have hind2 : ∀ j, μ (E j ∩ D j) = μ (E j) * μ (D j) := by
    intro j
    have h1 := hind.indepFun_finset (Finset.range j) (Finset.Ico j L)
      (Finset.disjoint_left.2 fun i hi hi' => by
        simp only [Finset.mem_range, Finset.mem_Ico] at hi hi'; omega) hmeas
    have h2 := h1.comp (hF j) (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)
    exact h2.measure_inter_preimage_eq_mul _ _ (hsm j)
      (measurableSet_le measurable_const continuous_abs.measurable)
  have hD : ∀ j ≤ L, μ (D j) ≤ 2 * q := by
    intro j hj
    have hsub : D j ⊆ {ω | x ≤ |psum Y L ω|} ∪ {ω | x ≤ |psum Y j ω|} := by
      intro ω hω
      have hω' : 2 * x ≤ |∑ i : Finset.Ico j L, Y i ω| := hω
      rw [hV2 j hj ω] at hω'
      by_contra hcon
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hcon
      have := abs_sub (psum Y L ω) (psum Y j ω)
      linarith [hcon.1, hcon.2]
    calc μ (D j) ≤ _ := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ ≤ q + q := add_le_add (hq L le_rfl) (hq j hj)
      _ = 2 * q := by ring
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (L + 1))) E := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro ω ha hb
    have ha' : F a (V1 a ω) ∈ s a := ha
    have hb' : F b (V1 b ω) ∈ s b := hb
    simp only [s, Set.mem_setOf_eq] at ha' hb'
    rcases lt_or_gt_of_ne hab with h | h
    · have h1 := ha'.1
      have h2 := hb'.2 a (Finset.mem_range.2 h)
      rw [hFV a ω a le_rfl] at h1; rw [hFV b ω a h.le] at h2; linarith
    · have h1 := hb'.1
      have h2 := ha'.2 b (Finset.mem_range.2 h)
      rw [hFV b ω b le_rfl] at h1; rw [hFV a ω b h.le] at h2; linarith
  have hsub : {ω | ∃ j ≤ L, 3 * x ≤ |psum Y j ω|} ⊆
      {ω | x ≤ |psum Y L ω|} ∪ ⋃ j ∈ Finset.range (L + 1), (E j ∩ D j) := by
    rintro ω ⟨j, hjL, hj⟩
    by_cases hL : x ≤ |psum Y L ω|
    · left; exact hL
    · right
      have hex : ∃ j, j ≤ L ∧ 3 * x ≤ |psum Y j ω| := ⟨j, hjL, hj⟩
      have hj0 := Nat.find_spec hex
      have hmin : ∀ i < Nat.find hex, ¬ (i ≤ L ∧ 3 * x ≤ |psum Y i ω|) :=
        fun i hi => Nat.find_min hex hi
      refine Set.mem_biUnion (x := Nat.find hex)
        (Finset.mem_coe.2 (Finset.mem_range.2 (by omega))) ⟨?_, ?_⟩
      · show F (Nat.find hex) (V1 (Nat.find hex) ω) ∈ s (Nat.find hex)
        refine ⟨by rw [hFV _ ω _ le_rfl]; exact hj0.2, fun i' hi' => ?_⟩
        rw [hFV _ ω i' (Finset.mem_range.1 hi').le]
        have := hmin i' (Finset.mem_range.1 hi')
        push_neg at this
        exact this (by have := Finset.mem_range.1 hi'; omega)
      · show 2 * x ≤ |∑ i : Finset.Ico (Nat.find hex) L, Y i ω|
        rw [hV2 _ hj0.1 ω]
        push_neg at hL
        have := abs_sub_abs_le_abs_sub (psum Y (Nat.find hex) ω) (psum Y L ω)
        rw [abs_sub_comm] at this
        linarith [hj0.2]
  calc μ {ω | ∃ j ≤ L, 3 * x ≤ |psum Y j ω|}
      ≤ μ ({ω | x ≤ |psum Y L ω|} ∪ ⋃ j ∈ Finset.range (L + 1), (E j ∩ D j)) := measure_mono hsub
    _ ≤ μ {ω | x ≤ |psum Y L ω|} + ∑ j ∈ Finset.range (L + 1), μ (E j ∩ D j) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _))
    _ ≤ q + ∑ j ∈ Finset.range (L + 1), μ (E j) * (2 * q) := by
        refine add_le_add (hq L le_rfl) (Finset.sum_le_sum fun j hj => ?_)
        rw [hind2 j]
        gcongr
        exact hD j (by have := Finset.mem_range.1 hj; omega)
    _ = q + μ (⋃ j ∈ Finset.range (L + 1), E j) * (2 * q) := by
        rw [← Finset.sum_mul, measure_biUnion_finset hdisj fun j _ => hEm j]
    _ ≤ q + 1 * (2 * q) := by gcongr; exact prob_le_one
    _ = 3 * q := by ring

lemma markov4 (Z : Ω → ℝ) (hint : Integrable (fun ω => Z ω ^ 4) μ) {x : ℝ} (hx : 0 < x) :
    μ {ω | x ≤ |Z ω|} ≤ ENNReal.ofReal ((∫ ω, Z ω ^ 4 ∂μ) / x ^ 4) := by
  have hx4 : 0 < x ^ 4 := by positivity
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => by positivity : 0 ≤ᵐ[μ] fun ω => Z ω ^ 4) hint (x ^ 4)
  have hsub : {ω | x ≤ |Z ω|} ⊆ {ω | x ^ 4 ≤ Z ω ^ 4} := by
    intro ω hω
    have h1 : x ^ 4 ≤ |Z ω| ^ 4 := pow_le_pow_left₀ hx.le hω 4
    rwa [Even.pow_abs (⟨2, rfl⟩ : Even 4)] at h1
  calc μ {ω | x ≤ |Z ω|} ≤ μ {ω | x ^ 4 ≤ Z ω ^ 4} := measure_mono hsub
    _ = ENNReal.ofReal (μ.real {ω | x ^ 4 ≤ Z ω ^ 4}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal ((∫ ω, Z ω ^ 4 ∂μ) / x ^ 4) :=
        ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ hx4]; linarith [h])

/-- maximal inequality for one block of a centred bounded independent sequence. -/
lemma block_bound (Y : ℕ → Ω → ℝ) (hind : iIndepFun Y μ) (hmeas : ∀ i, Measurable (Y i))
    (B : ℝ) (hb : ∀ i ω, |Y i ω| ≤ B) (h0 : ∀ i, ∫ ω, Y i ω ∂μ = 0)
    (σ2 : ℝ) (h2 : ∀ i, ∫ ω, Y i ω ^ 2 ∂μ ≤ σ2) (a L : ℕ) {x : ℝ} (hx : 0 < x) :
    μ {ω | ∃ l ≤ L, 3 * x ≤ |psum (Y ∘ (fun i => a + i)) l ω|} ≤
      3 * ENNReal.ofReal ((3 * L ^ 2 * σ2 ^ 2 + L * (B ^ 2 * σ2)) / x ^ 4) := by
  have hσ : 0 ≤ σ2 := (integral_nonneg fun ω => sq_nonneg (Y 0 ω)).trans (h2 0)
  have hind' : iIndepFun (Y ∘ (fun i => a + i)) μ := iIndepFun.precomp (g := fun i : ℕ => a + i) (add_right_injective a) hind
  have hmeas' : ∀ i, Measurable ((Y ∘ (fun i => a + i)) i) := fun i => hmeas _
  have hb' : ∀ i ω, |(Y ∘ (fun i => a + i)) i ω| ≤ B := fun i ω => hb _ ω
  have h4 : ∀ i, ∫ ω, (Y ∘ (fun i => a + i)) i ω ^ 4 ∂μ ≤ B ^ 2 * σ2 := by
    intro i
    have hY := hmeas (a + i)
    have hi2 : Integrable (fun ω => Y (a + i) ω ^ 2) μ :=
      int_of_bdd (B ^ 2) (hY.pow_const 2) fun ω => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb _ ω) 2
    have hi4 : Integrable (fun ω => Y (a + i) ω ^ 4) μ :=
      int_of_bdd (B ^ 4) (hY.pow_const 4) fun ω => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb _ ω) 4
    calc ∫ ω, Y (a + i) ω ^ 4 ∂μ ≤ ∫ ω, B ^ 2 * Y (a + i) ω ^ 2 ∂μ := by
          refine integral_mono hi4 (hi2.const_mul _) fun ω => ?_
          have h1 : Y (a + i) ω ^ 2 ≤ B ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb _ ω) 2
          have h2' : 0 ≤ Y (a + i) ω ^ 2 := sq_nonneg _
          show Y (a + i) ω ^ 4 ≤ B ^ 2 * Y (a + i) ω ^ 2
          nlinarith
      _ = B ^ 2 * ∫ ω, Y (a + i) ω ^ 2 ∂μ := integral_const_mul _ _
      _ ≤ B ^ 2 * σ2 := mul_le_mul_of_nonneg_left (h2 _) (sq_nonneg _)
  refine etemadi _ hind' hmeas' L x _ fun j hj => ?_
  have hmom := (moments _ hind' hmeas' B hb' (fun i => h0 _) σ2 (B ^ 2 * σ2)
    (fun i => h2 _) h4 j).2
  have hpm : Measurable (psum (Y ∘ (fun i => a + i)) j) :=
    Finset.measurable_sum _ fun i _ => hmeas' i
  have hint : Integrable (fun ω => psum (Y ∘ (fun i => a + i)) j ω ^ 4) μ := by
    refine int_of_bdd ((j * B) ^ 4) (hpm.pow_const 4) fun ω => ?_
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 4
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hb' i ω).trans ?_
    simp
  refine (markov4 _ hint hx).trans (ENNReal.ofReal_le_ofReal ?_)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hjL : (j:ℝ) ≤ L := by exact_mod_cast hj
  have hB2 : 0 ≤ B ^ 2 * σ2 := mul_nonneg (sq_nonneg _) hσ
  refine hmom.trans ?_
  have : (j:ℝ) ^ 2 ≤ (L:ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hjL 2
  nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg σ2),
    mul_le_mul_of_nonneg_right hjL hB2]

/-- truncation at level `τ`. -/
noncomputable def trunc (τ : ℝ) (x : ℝ) : ℝ := if |x| ≤ τ then x else 0

lemma trunc_meas (τ : ℝ) : Measurable (trunc τ) :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_id
    measurable_const

lemma trunc_abs {τ : ℝ} (hτ : 0 ≤ τ) (x : ℝ) : |trunc τ x| ≤ τ := by
  unfold trunc; split_ifs with h
  · exact h
  · simpa using hτ

lemma trunc_sq (τ x : ℝ) : trunc τ x ^ 2 ≤ x ^ 2 := by
  unfold trunc; split_ifs
  · exact le_rfl
  · simpa using sq_nonneg x

lemma trunc_tail {τ : ℝ} (hτ : 0 < τ) (x : ℝ) : |x - trunc τ x| ≤ x ^ 2 / τ := by
  unfold trunc; split_ifs with h
  · simp only [sub_self, abs_zero]; positivity
  · push_neg at h
    rw [sub_zero, le_div_iff₀ hτ, ← sq_abs]
    nlinarith [abs_nonneg x]

/-- one-space modulus bound for a centred i.i.d. square-integrable sequence, by truncation at
`τ`, block decomposition and Etemadi's inequality. -/
lemma mod_bound (ξ : ℕ → Ω → ℝ) (hind : iIndepFun ξ μ) (hmeas : ∀ i, Measurable (ξ i))
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ) (hL2 : MemLp (ξ 0) 2 μ)
    (h0 : ∫ ω, ξ 0 ω ∂μ = 0) (σ2 : ℝ) (hσ : ∫ ω, ξ 0 ω ^ 2 ∂μ ≤ σ2)
    {τ : ℝ} (hτ : 0 < τ) (Nmax L : ℕ) (hL : 1 ≤ L) {x : ℝ} (hx : 0 < x)
    (hdrift : (L:ℝ) * (σ2 / τ) ≤ x / 2) :
    μ {ω | ∃ i j : ℕ, i ≤ j ∧ j ≤ i + L ∧ j ≤ Nmax ∧ x ≤ |psum ξ j ω - psum ξ i ω|} ≤
      Nmax * μ {ω | τ < |ξ 0 ω|} + ((Nmax / L + 1 : ℕ) : ENNReal) *
        (3 * ENNReal.ofReal ((3 * ((2 * L : ℕ) : ℝ) ^ 2 * σ2 ^ 2 +
          ((2 * L : ℕ) : ℝ) * ((2 * τ) ^ 2 * σ2)) / (x / 12) ^ 4)) := by
  classical
  set c := ∫ ω, trunc τ (ξ 0 ω) ∂μ with hc
  set Y : ℕ → Ω → ℝ := fun i => (fun r => trunc τ r - c) ∘ ξ i with hY
  have hYind : iIndepFun Y μ := hind.comp (fun _ r => trunc τ r - c)
    (fun _ => (trunc_meas τ).sub_const c)
  have hYm : ∀ i, Measurable (Y i) := fun i => ((trunc_meas τ).sub_const c).comp (hmeas i)
  have htr_int : ∀ i, Integrable (fun ω => trunc τ (ξ i ω)) μ := fun i =>
    int_of_bdd τ ((trunc_meas τ).comp (hmeas i)) fun ω => trunc_abs hτ.le _
  have hcabs : |c| ≤ τ := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω => trunc τ (ξ 0 ω)) (C := τ)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact trunc_abs hτ.le _)
    simpa [Real.norm_eq_abs] using this
  have hYb : ∀ i ω, |Y i ω| ≤ 2 * τ := by
    intro i ω
    simp only [hY, Function.comp]
    have := abs_sub (trunc τ (ξ i ω)) c
    linarith [trunc_abs hτ.le (ξ i ω)]
  have hY0 : ∀ i, ∫ ω, Y i ω ∂μ = 0 := by
    intro i
    simp only [hY, Function.comp]
    rw [integral_sub (htr_int i) (integrable_const c), integral_const, probReal_univ, one_smul]
    have := ((hid i).comp (trunc_meas τ)).integral_eq
    simp only [Function.comp] at this
    rw [this, hc, sub_self]
  have hY2 : ∀ i, ∫ ω, Y i ω ^ 2 ∂μ ≤ σ2 := by
    intro i
    have e : ∫ ω, Y i ω ^ 2 ∂μ = ∫ ω, (trunc τ (ξ 0 ω) - c) ^ 2 ∂μ := by
      have := ((hid i).comp (((trunc_meas τ).sub_const c).pow_const 2)).integral_eq
      simpa [hY, Function.comp] using this
    rw [e]
    have hsq : Integrable (fun ω => trunc τ (ξ 0 ω) ^ 2) μ :=
      int_of_bdd (τ ^ 2) (((trunc_meas τ).comp (hmeas 0)).pow_const 2) fun ω => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (trunc_abs hτ.le _) 2
    have e2 : ∫ ω, (trunc τ (ξ 0 ω) - c) ^ 2 ∂μ = ∫ ω, trunc τ (ξ 0 ω) ^ 2 ∂μ - c ^ 2 := by
      have hp : ∀ ω, (trunc τ (ξ 0 ω) - c) ^ 2 =
          trunc τ (ξ 0 ω) ^ 2 + ((-2 * c) * trunc τ (ξ 0 ω) + c ^ 2) := fun ω => by ring
      simp only [hp]
      have hg1 : Integrable (fun ω => -2 * c * trunc τ (ξ 0 ω)) μ := (htr_int 0).const_mul _
      have hg : Integrable (fun ω => -2 * c * trunc τ (ξ 0 ω) + c ^ 2) μ :=
        hg1.add (integrable_const _)
      rw [integral_add hsq hg, integral_add hg1 (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul, ← hc]
      ring
    rw [e2]
    have h1 : ∫ ω, trunc τ (ξ 0 ω) ^ 2 ∂μ ≤ ∫ ω, ξ 0 ω ^ 2 ∂μ :=
      integral_mono hsq hL2.integrable_sq fun ω => trunc_sq τ _
    nlinarith [sq_nonneg c]
  have hcσ : |c| ≤ σ2 / τ := by
    have hξi : Integrable (ξ 0) μ := hL2.integrable one_le_two
    have e : c = -∫ ω, (ξ 0 ω - trunc τ (ξ 0 ω)) ∂μ := by
      rw [integral_sub hξi (htr_int 0), h0, hc]; ring
    rw [e, abs_neg]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ ω, |ξ 0 ω - trunc τ (ξ 0 ω)| ∂μ ≤ ∫ ω, ξ 0 ω ^ 2 / τ ∂μ :=
          integral_mono (hξi.sub (htr_int 0)).abs (hL2.integrable_sq.div_const τ)
            fun ω => trunc_tail hτ _
      _ = (∫ ω, ξ 0 ω ^ 2 ∂μ) / τ := integral_div _ _
      _ ≤ σ2 / τ := div_le_div_of_nonneg_right hσ hτ.le
  -- the event inclusion
  set Blk : ℕ → Set Ω := fun b =>
    {ω | ∃ l ≤ 2 * L, 3 * (x / 12) ≤ |psum (Y ∘ (fun i => b * L + i)) l ω|} with hBlk
  have hsub : {ω | ∃ i j : ℕ, i ≤ j ∧ j ≤ i + L ∧ j ≤ Nmax ∧ x ≤ |psum ξ j ω - psum ξ i ω|} ⊆
      (⋃ i ∈ Finset.range Nmax, {ω | τ < |ξ i ω|}) ∪ ⋃ b ∈ Finset.range (Nmax / L + 1), Blk b := by
    rintro ω ⟨i, j, hij, hjL, hjN, hxij⟩
    by_cases hbad : ∃ i' < Nmax, τ < |ξ i' ω|
    · obtain ⟨i', hi', h'⟩ := hbad
      left; exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hi')) h'
    · right
      push_neg at hbad
      have hpsum : ∀ k ≤ Nmax, psum ξ k ω = psum Y k ω + k * c := by
        intro k hk
        have e : ∀ i ∈ Finset.range k, ξ i ω = Y i ω + c := fun i hi => by
          simp only [hY, Function.comp, trunc,
            if_pos (hbad i (by have := Finset.mem_range.1 hi; omega))]
          ring
        rw [psum, psum, Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
      have hdiff : x / 2 ≤ |psum Y j ω - psum Y i ω| := by
        rw [hpsum j hjN, hpsum i (hij.trans hjN)] at hxij
        have hji : ((j:ℝ) - i) ≤ L := by
          have : (j:ℝ) ≤ i + L := by exact_mod_cast hjL
          linarith
        have hji0 : 0 ≤ (j:ℝ) - i := by
          have : (i:ℝ) ≤ j := by exact_mod_cast hij
          linarith
        have hcd : |((j:ℝ) - i) * c| ≤ L * (σ2 / τ) := by
          rw [abs_mul, abs_of_nonneg hji0]
          exact mul_le_mul hji hcσ (abs_nonneg _) (Nat.cast_nonneg _)
        have e : psum Y j ω + j * c - (psum Y i ω + i * c) =
            (psum Y j ω - psum Y i ω) + ((j:ℝ) - i) * c := by ring
        rw [e] at hxij
        have := abs_add_le (psum Y j ω - psum Y i ω) (((j:ℝ) - i) * c)
        linarith
      set b := i / L with hb
      have ha : b * L ≤ i := Nat.div_mul_le_self i L
      have ha2 : i < b * L + L := Nat.lt_div_mul_add hL
      have hshift : ∀ k, b * L ≤ k →
          psum (Y ∘ (fun i => b * L + i)) (k - b * L) ω = psum Y k ω - psum Y (b * L) ω := by
        intro k hk
        have : psum Y k ω = psum Y (b * L) ω + psum (Y ∘ (fun i => b * L + i)) (k - b * L) ω := by
          simp only [psum, Function.comp]
          rw [← Finset.sum_range_add (fun i => Y i ω) (b * L) (k - b * L), Nat.add_sub_cancel' hk]
        linarith
      refine Set.mem_biUnion (x := b) (Finset.mem_coe.2 (Finset.mem_range.2 ?_)) ?_
      · have : b ≤ Nmax / L := Nat.div_le_div_right (hij.trans hjN)
        omega
      · by_contra hno
        simp only [hBlk, Set.mem_setOf_eq, not_exists, not_and, not_le] at hno
        have h1 := hno (j - b * L) (by omega)
        have h2 := hno (i - b * L) (by omega)
        rw [hshift j (by omega)] at h1
        rw [hshift i ha] at h2
        have := abs_sub_le (psum Y j ω) (psum Y (b * L) ω) (psum Y i ω)
        rw [abs_sub_comm (psum Y (b * L) ω)] at this
        linarith
  calc μ {ω | ∃ i j : ℕ, i ≤ j ∧ j ≤ i + L ∧ j ≤ Nmax ∧ x ≤ |psum ξ j ω - psum ξ i ω|}
      ≤ μ ((⋃ i ∈ Finset.range Nmax, {ω | τ < |ξ i ω|}) ∪
          ⋃ b ∈ Finset.range (Nmax / L + 1), Blk b) := measure_mono hsub
    _ ≤ μ (⋃ i ∈ Finset.range Nmax, {ω | τ < |ξ i ω|}) +
          μ (⋃ b ∈ Finset.range (Nmax / L + 1), Blk b) := measure_union_le _ _
    _ ≤ ∑ i ∈ Finset.range Nmax, μ {ω | τ < |ξ i ω|} +
          ∑ b ∈ Finset.range (Nmax / L + 1), μ (Blk b) :=
        add_le_add (measure_biUnion_finset_le _ _) (measure_biUnion_finset_le _ _)
    _ ≤ ∑ i ∈ Finset.range Nmax, μ {ω | τ < |ξ 0 ω|} +
          ∑ b ∈ Finset.range (Nmax / L + 1), (3 * ENNReal.ofReal ((3 * ((2 * L : ℕ) : ℝ) ^ 2 *
            σ2 ^ 2 + ((2 * L : ℕ) : ℝ) * ((2 * τ) ^ 2 * σ2)) / (x / 12) ^ 4)) := by
        refine add_le_add (le_of_eq (Finset.sum_congr rfl fun i _ =>
          (hid i).measure_mem_eq (measurableSet_lt measurable_const continuous_abs.measurable)))
          (Finset.sum_le_sum fun b _ => ?_)
        exact block_bound Y hYind hYm (2 * τ) hYb hY0 σ2 hY2 (b * L) (2 * L) (by positivity)
    _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_range,
          nsmul_eq_mul, nsmul_eq_mul]

section Tri

variable {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]

/-- lattice modulus tightness of the scaled partial-sum process of a triangular array of centred
i.i.d. rows with bounded variances and a Lindeberg-type jump condition. -/
lemma rw_tight (P : ∀ n, Measure (Ωs n)) (hP : ∀ n, IsProbabilityMeasure (P n))
    (ξ : ∀ n, ℕ → Ωs n → ℝ) (hind : ∀ n, iIndepFun (ξ n) (P n))
    (hmeas : ∀ n i, Measurable (ξ n i)) (hid : ∀ n i, IdentDistrib (ξ n i) (ξ n 0) (P n) (P n))
    (hL2 : ∀ n, MemLp (ξ n 0) 2 (P n)) (h0 : ∀ n, ∫ ω, ξ n 0 ω ∂(P n) = 0)
    (σ2 : ℝ) (hσ : ∀ᶠ n in atTop, ∫ ω, ξ n 0 ω ^ 2 ∂(P n) ≤ σ2)
    (hUI : ∀ θ : ℝ, 0 < θ → Tendsto (fun n : ℕ => (n : ENNReal) *
      P n {ω | θ * Real.sqrt n < |ξ n 0 ω|}) atTop (𝓝 0))
    (T : ℝ) (hT : 0 < T) (ε : ℝ) (hε : 0 < ε) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, P n {ω | ∃ i j : ℕ, i ≤ j ∧ (j:ℝ) ≤ i + δ * n ∧
      (j:ℝ) ≤ T * n ∧ ε * Real.sqrt n ≤ |psum (ξ n) j ω - psum (ξ n) i ω|} ≤
        ENNReal.ofReal η := by
  set s' := max σ2 1 with hs'
  have hs'1 : 1 ≤ s' := le_max_right _ _
  have hs'0 : 0 < s' := by linarith
  set K := 6 * 12 ^ 4 * T / ε ^ 4 with hK
  have hK0 : 0 < K := by positivity
  set θ := Real.sqrt (η / (64 * K * s')) with hθ
  have hθ0 : 0 < θ := Real.sqrt_pos.2 (by positivity)
  have hθ2 : θ ^ 2 = η / (64 * K * s') := Real.sq_sqrt (by positivity)
  set δ := min T (min (η / (192 * K * s' ^ 2)) (θ * ε / (4 * s'))) with hδ
  have hδ0 : 0 < δ := lt_min hT (lt_min (by positivity) (by positivity))
  have hδT : δ ≤ T := min_le_left _ _
  have hδ1 : δ ≤ η / (192 * K * s' ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ θ * ε / (4 * s') := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ0, ?_⟩
  have hJ : ∀ᶠ n : ℕ in atTop, ((⌈T⌉₊ : ℕ) : ENNReal) *
      ((n : ENNReal) * P n {ω | θ * Real.sqrt n < |ξ n 0 ω|}) < ENNReal.ofReal (η / 2) := by
    have := ENNReal.Tendsto.const_mul (a := ((⌈T⌉₊ : ℕ) : ENNReal)) (hUI θ hθ0)
      (Or.inr (ENNReal.natCast_ne_top _))
    rw [mul_zero] at this
    exact (tendsto_order.1 this).2 _ (ENNReal.ofReal_pos.2 (by linarith))
  filter_upwards [hJ, hσ, eventually_ge_atTop ⌈1 / δ⌉₊, eventually_ge_atTop 1]
    with n hJn hσn hnδ hn1
  have := hP n
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hδn : 1 ≤ δ * n := by
    have h1 : 1 / δ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hnδ)
    rw [div_le_iff₀ hδ0] at h1; linarith
  set Nmax := ⌊T * n⌋₊ with hNmax
  set L := ⌈δ * n⌉₊ with hLdef
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hLr : (L:ℝ) ≤ 2 * δ * n := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ δ * n); linarith
  have hLr' : δ * n ≤ L := Nat.le_ceil _
  have hNr : (Nmax:ℝ) ≤ T * n := Nat.floor_le (by positivity)
  set τ := θ * Real.sqrt n with hτdef
  have hτ : 0 < τ := by positivity
  set x := ε * Real.sqrt n with hxdef
  have hx : 0 < x := by positivity
  have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnpos.le
  have hdrift : (L:ℝ) * (s' / τ) ≤ x / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hτ]
    have hxτ : x / 2 * τ = ε * θ * n / 2 := by
      rw [hxdef, hτdef, show ε * Real.sqrt n / 2 * (θ * Real.sqrt n) =
        ε * θ * (Real.sqrt n * Real.sqrt n) / 2 by ring, hsn]
    rw [hxτ]
    calc (L:ℝ) * s' ≤ 2 * δ * n * s' := mul_le_mul_of_nonneg_right hLr hs'0.le
      _ ≤ 2 * (θ * ε / (4 * s')) * n * s' := by gcongr
      _ = ε * θ * n / 2 := by field_simp; ring
  have hmb := mod_bound (ξ n) (hind n) (hmeas n) (hid n) (hL2 n) (h0 n) s'
    (hσn.trans (le_max_left _ _)) hτ Nmax L hL1 hx hdrift
  have hsub : {ω | ∃ i j : ℕ, i ≤ j ∧ (j:ℝ) ≤ i + δ * n ∧
      (j:ℝ) ≤ T * n ∧ ε * Real.sqrt n ≤ |psum (ξ n) j ω - psum (ξ n) i ω|} ⊆
      {ω | ∃ i j : ℕ, i ≤ j ∧ j ≤ i + L ∧ j ≤ Nmax ∧ x ≤ |psum (ξ n) j ω - psum (ξ n) i ω|} := by
    rintro ω ⟨i, j, hij, hj1, hj2, hjx⟩
    refine ⟨i, j, hij, ?_, Nat.le_floor hj2, hjx⟩
    have : (j:ℝ) ≤ i + L := hj1.trans (by linarith [hLr'])
    exact_mod_cast this
  refine (measure_mono hsub).trans (hmb.trans ?_)
  have hjump : (Nmax : ENNReal) * P n {ω | τ < |ξ n 0 ω|} ≤ ENNReal.ofReal (η / 2) := by
    refine le_trans ?_ hJn.le
    rw [← mul_assoc]
    gcongr
    have : Nmax ≤ ⌈T⌉₊ * n := by
      have h1 : (Nmax:ℝ) ≤ ⌈T⌉₊ * n :=
        hNr.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hnpos.le)
      exact_mod_cast h1
    exact_mod_cast this
  set Z := 48 * δ * s' ^ 2 + 16 * θ ^ 2 * s' with hZ
  have hZ0 : 0 < Z := by positivity
  set r := (3 * ((2 * L : ℕ) : ℝ) ^ 2 * s' ^ 2 + ((2 * L : ℕ) : ℝ) * ((2 * τ) ^ 2 * s')) /
    (x / 12) ^ 4 with hr
  have hr0 : 0 ≤ r := by positivity
  have hx4 : (x / 12) ^ 4 = ε ^ 4 * (n:ℝ) ^ 2 / 12 ^ 4 := by
    rw [hxdef, div_pow, mul_pow, show Real.sqrt n ^ 4 = (Real.sqrt n * Real.sqrt n) ^ 2 by ring, hsn]
  have h2L : ((2 * L : ℕ) : ℝ) ≤ 4 * δ * n := by push_cast; linarith
  have hτ2 : (2 * τ) ^ 2 = 4 * θ ^ 2 * n := by
    rw [hτdef, show (2 * (θ * Real.sqrt n)) ^ 2 = 4 * θ ^ 2 * (Real.sqrt n * Real.sqrt n) by ring,
      hsn]
  have hnum : 3 * ((2 * L : ℕ) : ℝ) ^ 2 * s' ^ 2 + ((2 * L : ℕ) : ℝ) * ((2 * τ) ^ 2 * s') ≤
      (n:ℝ) ^ 2 * δ * Z := by
    rw [hτ2]
    have h0' : 0 ≤ ((2 * L : ℕ) : ℝ) := Nat.cast_nonneg _
    calc 3 * ((2 * L : ℕ) : ℝ) ^ 2 * s' ^ 2 + ((2 * L : ℕ) : ℝ) * (4 * θ ^ 2 * n * s')
        ≤ 3 * (4 * δ * n) ^ 2 * s' ^ 2 + (4 * δ * n) * (4 * θ ^ 2 * n * s') := by
          gcongr
      _ = (n:ℝ) ^ 2 * δ * Z := by rw [hZ]; ring
  have hrb : r ≤ 12 ^ 4 * δ * Z / ε ^ 4 := by
    calc r = (3 * ((2 * L : ℕ) : ℝ) ^ 2 * s' ^ 2 + ((2 * L : ℕ) : ℝ) * ((2 * τ) ^ 2 * s')) /
          (ε ^ 4 * (n:ℝ) ^ 2 / 12 ^ 4) := by rw [hr, hx4]
      _ ≤ ((n:ℝ) ^ 2 * δ * Z) / (ε ^ 4 * (n:ℝ) ^ 2 / 12 ^ 4) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 12 ^ 4 * δ * Z / ε ^ 4 := by field_simp
  have hk : (((Nmax / L + 1 : ℕ)) : ℝ) ≤ 2 * T / δ := by
    push_cast
    have h1 : ((Nmax / L : ℕ) : ℝ) ≤ (Nmax : ℝ) / L := Nat.cast_div_le
    have h2 : (Nmax : ℝ) / L ≤ T / δ := by
      rw [div_le_div_iff₀ (by positivity) hδ0]
      calc (Nmax:ℝ) * δ ≤ T * n * δ := mul_le_mul_of_nonneg_right hNr hδ0.le
        _ = T * (δ * n) := by ring
        _ ≤ T * L := mul_le_mul_of_nonneg_left hLr' hT.le
    have h3 : 1 ≤ T / δ := by rw [le_div_iff₀ hδ0]; linarith
    have : 2 * T / δ = T / δ + T / δ := by ring
    linarith
  have hblock : (((Nmax / L + 1 : ℕ)) : ENNReal) * (3 * ENNReal.ofReal r) ≤
      ENNReal.ofReal (η / 2) := by
    rw [← ENNReal.ofReal_natCast, show (3 : ENNReal) = ENNReal.ofReal 3 by simp,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk0 : (0:ℝ) ≤ ((Nmax / L + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc (((Nmax / L + 1 : ℕ)) : ℝ) * (3 * r) ≤ (2 * T / δ) * (3 * (12 ^ 4 * δ * Z / ε ^ 4)) :=
          mul_le_mul hk (by linarith) (by positivity) (by positivity)
      _ = K * (48 * δ * s' ^ 2) + K * (16 * θ ^ 2 * s') := by rw [hK, hZ]; field_simp; ring
      _ ≤ K * (48 * (η / (192 * K * s' ^ 2)) * s' ^ 2) + K * (16 * θ ^ 2 * s') := by gcongr
      _ = η / 2 := by rw [hθ2]; field_simp; ring
  calc (Nmax : ENNReal) * P n {ω | τ < |ξ n 0 ω|} +
        (((Nmax / L + 1 : ℕ)) : ENNReal) * (3 * ENNReal.ofReal r)
      ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hjump hblock
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring

end Tri

end SQRW

namespace SQDK

open MeasureTheory ProbabilityTheory Filter Topology

/-- the Lindeberg-type tail condition for a fixed square-integrable law. -/
lemma tail_condition {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) (hint : Integrable (fun ω => Y ω ^ 2) P)
    (θ : ℝ) (hθ : 0 < θ) :
    Tendsto (fun n : ℕ => (n : ENNReal) * P {ω | θ * Real.sqrt n < |Y ω|}) atTop (𝓝 0) := by
  set F : Ω → ENNReal := fun ω => ENNReal.ofReal (Y ω ^ 2 / θ ^ 2) with hF
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp ((hY.pow_const 2).div_const _)
  set A : ℕ → Set Ω := fun n => {ω | θ * Real.sqrt n < |Y ω|} with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hY)
  set g : ℕ → Ω → ENNReal := fun n => (A n).indicator F with hg
  have hle : ∀ n : ℕ, (n : ENNReal) * P (A n) ≤ ∫⁻ ω, g n ω ∂P := by
    intro n
    rw [← lintegral_indicator_const (hAm n), hg]
    refine lintegral_mono fun ω => ?_
    beta_reduce
    by_cases h : ω ∈ A n
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, hF]
      have h1 : θ * Real.sqrt n < |Y ω| := h
      have h2 : (θ * Real.sqrt n) ^ 2 < |Y ω| ^ 2 := by
        have : 0 ≤ θ * Real.sqrt n := by positivity
        nlinarith
      have h3 : (n : ℝ) ≤ Y ω ^ 2 / θ ^ 2 := by
        rw [le_div_iff₀ (by positivity), sq_abs] at *
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h2
        linarith
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal h3
    · rw [Set.indicator_of_notMem h]
      exact bot_le
  have hlim : Tendsto (fun n => ∫⁻ ω, g n ω ∂P) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (μ := P) (f := fun _ => 0) F
      (fun n => hFm.indicator (hAm n))
      (fun n => ae_of_all _ fun ω => Set.indicator_le_self _ _ ω) ?_ ?_
    · simpa using this
    · have : ∫⁻ ω, F ω ∂P = ENNReal.ofReal (∫ ω, Y ω ^ 2 / θ ^ 2 ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
          (ae_of_all _ fun ω => by positivity)).symm
      rw [this]
      exact ENNReal.ofReal_ne_top
    · refine ae_of_all _ fun ω => ?_
      have hev : ∀ᶠ n : ℕ in atTop, ω ∉ A n := by
        have ht : Tendsto (fun n : ℕ => θ * Real.sqrt n) atTop atTop :=
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hθ
        filter_upwards [ht.eventually_ge_atTop |Y ω|] with n hn
        simp only [hA, Set.mem_setOf_eq, not_lt]
        exact hn
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      simp [hg, Set.indicator_of_notMem hn]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => bot_le) hle

/-- **Lattice modulus** of the Donsker walk (Billingsley's tightness condition on the lattice). -/
theorem walk_lattice_mod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hmeas : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hint : Integrable (fun ω => X 0 ω ^ 2) P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) (hvar : ∫ ω, X 0 ω ^ 2 ∂P = 1)
    (ε : ℝ) (hε : 0 < ε) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, P {ω | ∃ i j : ℕ, i ≤ j ∧ (j:ℝ) ≤ i + δ * n ∧
      (j:ℝ) ≤ 2 * n ∧ ε * Real.sqrt n ≤ |SQRW.psum X j ω - SQRW.psum X i ω|} ≤
        ENNReal.ofReal η := by
  have hL2 : MemLp (X 0) 2 P :=
    (memLp_two_iff_integrable_sq (hmeas 0).aestronglyMeasurable).2 hint
  exact SQRW.rw_tight (Ωs := fun _ => Ω) (fun _ => P) (fun _ => inferInstance) (fun _ => X)
    (fun _ => hindep) (fun _ => hmeas) (fun _ => hident) (fun _ => hL2) (fun _ => hmean) 1
    (Eventually.of_forall fun _ => hvar.le) (fun θ hθ => tail_condition (hmeas 0) hint θ hθ)
    2 two_pos ε hε η hη

end SQDK

end part_k2

open MeasureTheory ProbabilityTheory Set Filter Topology in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hmeas : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) (hmean : ∫ ω, X 0 ω ∂P = 0)
    {ι : Type*} {l : Filter ι} (n : ι → ℕ) (hn : Tendsto n l atTop) (K : ι → Ω → ℝ)
    (hK : TendstoInMeasure P (fun i ω => K i ω / n i) l (fun _ => 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun i => P {ω | ∃ a ≤ n i, ∃ b ≤ n i, |(b : ℝ) - a| ≤ K i ω ∧
      ε * Real.sqrt (n i) ≤ |∑ k ∈ Finset.range b, X k ω - ∑ k ∈ Finset.range a, X k ω|})
      l (𝓝 0) := by
  have hvar_eq : variance (X 0) P = ∫ ω, X 0 ω ^ 2 ∂P :=
    variance_of_integral_eq_zero (hmeas 0).aemeasurable hmean
  set v := variance (X 0) P with hv
  have hn1 : ∀ᶠ i in l, 1 ≤ n i := hn.eventually_ge_atTop 1
  rcases (variance_nonneg (X 0) P).eq_or_lt with hv0 | hvpos
  · have hX0 : ∀ k, ∀ᵐ ω ∂P, X k ω = 0 := by
      intro k
      have h0 : ∀ᵐ ω ∂P, X 0 ω = 0 := by
        have := ae_eq_integral_of_variance_eq_zero hL2 hv0.symm
        filter_upwards [this] with ω hω
        rw [hω]; exact hmean
      have hm : MeasurableSet {x : ℝ | x ≠ 0} := (measurableSet_singleton 0).compl
      have : P {ω | X k ω ≠ 0} = P {ω | X 0 ω ≠ 0} := (hident k).measure_mem_eq hm
      rw [ae_iff] at h0 ⊢
      rw [this]; exact h0
    have hall : ∀ᵐ ω ∂P, ∀ k, X k ω = 0 := ae_all_iff.2 hX0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn1] with i hi
    symm
    rw [← nonpos_iff_eq_zero]
    refine (measure_mono_null (t := {ω | ¬ ∀ k, X k ω = 0}) ?_ ?_).le
    · rintro ω ⟨a, -, b, -, -, hab⟩ hω
      simp only [hω, Finset.sum_const_zero, sub_zero, abs_zero] at hab
      have : 0 < ε * Real.sqrt (n i) :=
        mul_pos hε (Real.sqrt_pos.2 (by exact_mod_cast hi))
      linarith
    · rw [← ae_iff]; exact hall
  · set σ := Real.sqrt v with hσ
    have hσpos : 0 < σ := Real.sqrt_pos.2 hvpos
    set Y : ℕ → Ω → ℝ := fun k ω => σ⁻¹ * X k ω with hY
    have hYm : ∀ k, Measurable (Y k) := fun k => (hmeas k).const_mul _
    have hYind : iIndepFun Y P :=
      hindep.comp (fun _ x => σ⁻¹ * x) (fun _ => measurable_const.mul measurable_id)
    have hYid : ∀ k, IdentDistrib (Y k) (Y 0) P P := fun k =>
      (hident k).comp (measurable_const.mul measurable_id)
    have hint2 : Integrable (fun ω => X 0 ω ^ 2) P := hL2.integrable_sq
    have hYsq : (fun ω => Y 0 ω ^ 2) = fun ω => (σ⁻¹) ^ 2 * X 0 ω ^ 2 := by
      funext ω; simp only [hY]; ring
    have hYint : Integrable (fun ω => Y 0 ω ^ 2) P := by
      rw [hYsq]; exact hint2.const_mul _
    have hYmean : ∫ ω, Y 0 ω ∂P = 0 := by
      simp only [hY]; rw [integral_const_mul, hmean, mul_zero]
    have hYvar : ∫ ω, Y 0 ω ^ 2 ∂P = 1 := by
      rw [hYsq, integral_const_mul, ← hvar_eq, inv_pow, hσ, Real.sq_sqrt hvpos.le]
      exact inv_mul_cancel₀ hvpos.ne'
    rw [ENNReal.tendsto_nhds_zero]
    intro e he
    by_cases htop : e = ⊤
    · exact Eventually.of_forall fun i => htop ▸ le_top
    set η : ℝ := e.toReal / 2 with hη
    have hηpos : 0 < η := by
      have : 0 < e.toReal := ENNReal.toReal_pos he.ne' htop
      positivity
    have he2 : ENNReal.ofReal η + ENNReal.ofReal η = e := by
      rw [← ENNReal.ofReal_add hηpos.le hηpos.le, hη, add_halves, ENNReal.ofReal_toReal htop]
    obtain ⟨δ, hδ, hev⟩ := SQDK.walk_lattice_mod hYm hYind hYid hYint hYmean hYvar (ε / σ)
      (div_pos hε hσpos) η hηpos
    have hev' := hn.eventually hev
    have hKev : ∀ᶠ i in l, P {ω | δ ≤ dist (K i ω / n i) 0} ≤ ENNReal.ofReal η := by
      have := (tendstoInMeasure_iff_dist.1 hK) δ hδ
      exact (ENNReal.tendsto_nhds_zero.1 this) _ (ENNReal.ofReal_pos.2 hηpos)
    filter_upwards [hev', hKev, hn1] with i hi hKi hni
    have hnpos : (0 : ℝ) < n i := by exact_mod_cast hni
    have hsub : {ω | ∃ a ≤ n i, ∃ b ≤ n i, |(b : ℝ) - a| ≤ K i ω ∧
        ε * Real.sqrt (n i) ≤ |∑ k ∈ Finset.range b, X k ω - ∑ k ∈ Finset.range a, X k ω|} ⊆
        {ω | δ ≤ dist (K i ω / n i) 0} ∪ {ω | ∃ a b : ℕ, a ≤ b ∧ (b:ℝ) ≤ a + δ * n i ∧
          (b:ℝ) ≤ 2 * n i ∧ ε / σ * Real.sqrt (n i) ≤ |SQRW.psum Y b ω - SQRW.psum Y a ω|} := by
      rintro ω ⟨a, ha, b, hb, hab, hS⟩
      by_cases hc : δ ≤ dist (K i ω / n i) 0
      · exact Or.inl hc
      right
      rw [Real.dist_eq, sub_zero, not_le] at hc
      have hKlt : K i ω < δ * n i := by
        have := (abs_lt.1 hc).2
        rwa [div_lt_iff₀ hnpos] at this
      have hpsum : ∀ c d : ℕ, SQRW.psum Y d ω - SQRW.psum Y c ω =
          σ⁻¹ * (∑ k ∈ Finset.range d, X k ω - ∑ k ∈ Finset.range c, X k ω) := by
        intro c d
        simp only [SQRW.psum, hY, ← Finset.mul_sum]
        ring
      have hS' : ε / σ * Real.sqrt (n i) ≤
          |σ⁻¹ * (∑ k ∈ Finset.range b, X k ω - ∑ k ∈ Finset.range a, X k ω)| := by
        rw [abs_mul, abs_of_pos (inv_pos.2 hσpos), div_eq_inv_mul, mul_comm σ⁻¹ ε, mul_assoc,
          mul_comm σ⁻¹, ← mul_assoc]
        exact (mul_le_mul_of_nonneg_right hS (inv_nonneg.2 hσpos.le)).trans
          (le_of_eq (mul_comm _ _))
      have hai : (a : ℝ) ≤ n i := by exact_mod_cast ha
      have hbi : (b : ℝ) ≤ n i := by exact_mod_cast hb
      rcases le_total a b with hle | hle
      · refine ⟨a, b, hle, ?_, by linarith, ?_⟩
        · have := (abs_le.1 hab).2; linarith
        · rw [hpsum]; exact hS'
      · refine ⟨b, a, hle, ?_, by linarith, ?_⟩
        · have := (abs_le.1 hab).1; linarith
        · rw [hpsum, ← abs_neg, ← mul_neg, neg_sub]; exact hS'
    calc _ ≤ P ({ω | δ ≤ dist (K i ω / n i) 0} ∪ _) := measure_mono hsub
      _ ≤ P {ω | δ ≤ dist (K i ω / n i) 0} + _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal η + ENNReal.ofReal η := add_le_add hKi hi
      _ = e := he2
