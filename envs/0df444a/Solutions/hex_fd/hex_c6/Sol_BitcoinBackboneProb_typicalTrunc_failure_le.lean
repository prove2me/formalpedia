-- Prove2me | solution 1 for BitcoinBackboneProb.typicalTrunc_failure_le
-- status  : ACCEPTED   (prove)
-- author  : @pitimespi
-- created : 2026-10-30T00:43:13.422112+00:00
-- url     : https://prove2.me/submissions/8444e3ce-48aa-493d-b258-5528ae7b3db5

import Definitions.hex_03.hex_5b.Def_BitcoinBackboneProb
import Theorems.hex_d7.hex_8c.Thm_BitcoinBackboneProb_integral_advCount
import Theorems.hex_92.hex_c0.Thm_BitcoinBackboneProb_integral_roundY
import Theorems.hex_46.hex_e3.Thm_BitcoinBackboneProb_sets_hoeffding
import Theorems.hex_25.hex_10.Thm_BitcoinBackboneProb_typicalOn_failure_le

open BitcoinBackboneProb BitcoinBackbone
open MeasureTheory ProbabilityTheory

private theorem integral_pi_prod_ber (m : ℕ) (p : unitInterval) (g : Fin m → Bool → ℝ) :
    ∫ f : Fin m → Bool, ∏ i, g i (f i) ∂(Measure.pi fun _ => ber p) =
      ∏ i, ((p : ℝ) * g i true + (1 - (p : ℝ)) * g i false) := by
  rw [integral_fintype_prod_eq_prod]
  congr 1; ext i
  simp [ber, integral_bernoulliMeasure]

private theorem integral_pi_eval_ber (m : ℕ) (p : unitInterval) (j : Fin m) (g : Bool → ℝ) :
    ∫ f : Fin m → Bool, g (f j) ∂(Measure.pi fun _ => ber p) =
      (p : ℝ) * g true + (1 - (p : ℝ)) * g false := by
  have h := integral_pi_prod_ber m p (fun i b => if i = j then g b else 1)
  simp only [Finset.prod_ite_eq', Finset.mem_univ, if_true] at h
  rw [h]
  rw [Finset.prod_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp

private theorem honestCount_eq_zero_iff {n t : ℕ} (ρ : Round n t) :
    honestCount ρ = 0 ↔ ∀ i, ρ.1 i = false := by
  simp [honestCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

private theorem honestCount_eq_one_iff {n t : ℕ} (ρ : Round n t) (i : Fin n) :
    (∀ j, ρ.1 j = decide (j = i)) → honestCount ρ = 1 := by
  intro h
  unfold honestCount
  rw [Finset.card_eq_one]
  exact ⟨i, by ext j; simp [h j]⟩

private theorem roundY_real_eq {n t : ℕ} (ρ : Round n t) :
    (roundY ρ : ℝ) = ∑ i, ∏ j, (if ρ.1 j = decide (j = i) then (1 : ℝ) else 0) := by
  simp only [Finset.prod_boole, Finset.mem_univ, true_implies]
  rw [Finset.sum_boole]
  unfold roundY
  by_cases h : honestCount ρ = 1
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
    have hf : ∀ j, ρ.1 j = decide (j = a) := by
      intro j
      have := congrArg (fun s => j ∈ s) ha
      simp at this
      cases hj : ρ.1 j <;> simp_all
    have : (Finset.univ.filter fun i => ∀ j, ρ.1 j = decide (j = i)) = {a} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hi; have := (hi a).symm.trans (hf a); simpa [eq_comm] using this
      · rintro rfl; exact hf
    simp [h, this]
  · have : (Finset.univ.filter fun i => ∀ j, ρ.1 j = decide (j = i)) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hi; exact h (honestCount_eq_one_iff ρ i hi)
    simp [h, this]

private theorem roundX_real_eq {n t : ℕ} (ρ : Round n t) :
    (roundX ρ : ℝ) = 1 - ∏ i, (if ρ.1 i = false then (1 : ℝ) else 0) := by
  rw [Finset.prod_boole]
  unfold roundX
  have := honestCount_eq_zero_iff ρ
  by_cases h : honestCount ρ = 0
  · simp [h, this.1 h]
  · have h' : ¬ ∀ i, ρ.1 i = false := fun h'' => h (this.2 h'')
    simp [Nat.pos_of_ne_zero h, h']

private theorem advCount_real_eq {n t : ℕ} (ρ : Round n t) :
    (advCount ρ : ℝ) = ∑ j, (if ρ.2 j = true then (1 : ℝ) else 0) := by
  simp [advCount, Finset.sum_boole]

private theorem integral_round_fst (n t : ℕ) (p : unitInterval) (g : (Fin n → Bool) → ℝ) :
    ∫ ρ, g ρ.1 ∂(roundMeasure n t p) = ∫ f, g f ∂(Measure.pi fun _ => ber p) := by
  unfold roundMeasure
  rw [integral_fun_fst]; simp

private theorem integral_round_snd (n t : ℕ) (p : unitInterval) (g : (Fin t → Bool) → ℝ) :
    ∫ ρ, g ρ.2 ∂(roundMeasure n t p) = ∫ f, g f ∂(Measure.pi fun _ => ber p) := by
  unfold roundMeasure
  rw [integral_fun_snd]; simp

private theorem integral_trace_eval (n t : ℕ) (p : unitInterval) (r : ℕ) (g : Round n t → ℝ) :
    ∫ ω, g (ω r) ∂(P n t p) = ∫ ρ, g ρ ∂(roundMeasure n t p) := by
  unfold P
  conv_rhs => rw [← Measure.infinitePi_map_eval (fun _ : ℕ => roundMeasure n t p) r]
  rw [integral_map (measurable_pi_apply r).aemeasurable (Measurable.of_discrete.aestronglyMeasurable)]

private theorem advCount_le {n t : ℕ} (ρ : Round n t) : advCount ρ ≤ t := by
  unfold advCount
  exact (Finset.card_filter_le _ _).trans (by simp)

private theorem roundY_le_one {n t : ℕ} (ρ : Round n t) : roundY ρ ≤ 1 := by
  unfold roundY; split_ifs <;> simp

private theorem hoeffding_core (n t : ℕ) (p : unitInterval) (S T : Finset ℕ) (hTS : T ⊆ S)
    (j : ℕ) (ε : ℝ)
    (hεdef : ε = j + T.card * (n * p * (1 - (p : ℝ)) ^ (n - 1)) - S.card * (t * p))
    (hε : 0 ≤ ε) :
    (P n t p).real {ω | ∑ i ∈ T, Y ω i + j ≤ ∑ i ∈ S, Z ω i} ≤
      Real.exp (-2 * ε ^ 2 / (S.card * ((t : ℝ) + 1) ^ 2)) := by
  classical
  set y : ℝ := n * p * (1 - (p : ℝ)) ^ (n - 1) with hy
  set z : ℝ := t * p with hz
  let V : ℕ → Round n t → ℝ := fun i ρ => (advCount ρ : ℝ) - if i ∈ T then (roundY ρ : ℝ) else 0
  have hVint : ∀ i, ∫ ω, V i (ω i) ∂(P n t p) = z - if i ∈ T then y else 0 := by
    intro i
    rw [integral_trace_eval n t p i (V i)]
    simp only [V]
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_advCount]
    split_ifs
    · rw [integral_roundY]
    · simp [hz]
  let Xf : ℕ → Trace n t → ℝ := fun i ω => V i (ω i) - (z - if i ∈ T then y else 0)
  have hind : iIndepFun Xf (P n t p) :=
    iIndepFun_infinitePi (X := fun i ρ => V i ρ - (z - if i ∈ T then y else 0))
      (fun _ => Measurable.of_discrete)
  have hsub : ∀ i ∈ S, HasSubgaussianMGF (Xf i) ((‖(t : ℝ) - (-1)‖₊ / 2) ^ 2) (P n t p) := by
    intro i _
    have h := hasSubgaussianMGF_of_mem_Icc (X := fun ω => V i (ω i)) (μ := P n t p)
      (a := -1) (b := t) ((Measurable.of_discrete (f := V i)).comp (measurable_pi_apply i)).aemeasurable
      (ae_of_all _ (fun ω => by
        have h1 := advCount_le (ω i)
        have h2 := roundY_le_one (ω i)
        have h1' : (advCount (ω i) : ℝ) ≤ t := by exact_mod_cast h1
        have h2' : (roundY (ω i) : ℝ) ≤ 1 := by exact_mod_cast h2
        have h3 : (0 : ℝ) ≤ advCount (ω i) := Nat.cast_nonneg _
        have h4 : (0 : ℝ) ≤ roundY (ω i) := Nat.cast_nonneg _
        simp only [V, Set.mem_Icc]
        split_ifs <;> constructor <;> linarith))
    rw [hVint i] at h
    exact h
  have hH := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub hε
  have hset : {ω : Trace n t | ∑ i ∈ T, Y ω i + j ≤ ∑ i ∈ S, Z ω i} =
      {ω | ε ≤ ∑ i ∈ S, Xf i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Xf, V]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hTS]
    simp only [Finset.sum_const, nsmul_eq_mul, hεdef]
    have : ∀ i, (advCount (ω i) : ℝ) = Z ω i := fun i => rfl
    have : ∀ i, (roundY (ω i) : ℝ) = Y ω i := fun i => rfl
    simp only [*]
    constructor
    · intro h
      have : ((∑ i ∈ T, Y ω i + j : ℕ) : ℝ) ≤ ((∑ i ∈ S, Z ω i : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this
      linarith
    · intro h
      have : ((∑ i ∈ T, Y ω i + j : ℕ) : ℝ) ≤ ((∑ i ∈ S, Z ω i : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
  rw [hset]
  refine hH.trans (le_of_eq ?_)
  congr 1
  simp only [Finset.sum_const, nsmul_eq_mul]
  push_cast
  rw [sub_neg_eq_add, Real.norm_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos S.card with h | h
  · simp [h]
  · have : (0 : ℝ) < S.card := by exact_mod_cast h
    field_simp

private theorem exp_le_rate (ε m c k s : ℝ) (hc : 0 < c) (hs : 0 < s) (hsk : s ≤ k + 1)
    (hm : 0 ≤ m) (hk : 0 ≤ k + 1) (hε : (k + 1) * m ≤ 2 * ε) :
    Real.exp (-2 * ε ^ 2 / (s * c)) ≤ Real.exp (-(m ^ 2 / (2 * c)) * (k + 1)) := by
  apply Real.exp_le_exp.2
  have h1 : 0 ≤ (k + 1) * m := mul_nonneg hk hm
  have h2 : ((k + 1) * m) ^ 2 ≤ (2 * ε) ^ 2 := pow_le_pow_left₀ h1 hε 2
  have h3 : m ^ 2 * (k + 1) * s ≤ m ^ 2 * (k + 1) * (k + 1) :=
    mul_le_mul_of_nonneg_left hsk (by positivity)
  have e : -2 * ε ^ 2 / (s * c) = -(2 * ε ^ 2 / (s * c)) := by ring
  rw [e, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith

private theorem honestCount_toExecution {n t : ℕ} (ω : Trace n t) (L : ℕ)
    (base advParent : ℕ → ℕ → BitcoinBackbone.Chain) (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ L) :
    (toExecution ω L base advParent).honestCount r = honestCount (ω r) := by
  unfold BitcoinBackbone.Execution.honestCount honestCount
  rw [show (toExecution ω L base advParent).n = n from rfl, Finset.card_filter, Finset.card_filter]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp [toExecution, i.isLt, h1, h2]

private theorem Y_toExecution {n t : ℕ} (ω : Trace n t) (L : ℕ)
    (base advParent : ℕ → ℕ → BitcoinBackbone.Chain) (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ L) :
    (toExecution ω L base advParent).Y r = Y ω r := by
  unfold BitcoinBackbone.Execution.Y
  rw [honestCount_toExecution ω L base advParent r h1 h2]
  rfl

private theorem Y_toExecution_after {n t : ℕ} (ω : Trace n t) (L : ℕ)
    (base advParent : ℕ → ℕ → BitcoinBackbone.Chain) (r : ℕ) (hn : 0 < n) (h : L < r) :
    (toExecution ω L base advParent).Y r = 1 := by
  have hm : ∀ q, q ∈ Finset.range n →
      ((toExecution ω L base advParent).mined q r = true ↔ q = 0) := by
    intro q hq
    rw [Finset.mem_range] at hq
    simp only [toExecution, dif_pos hq]
    rw [if_neg (by omega)]
    simp [h]
  have hc : (toExecution ω L base advParent).honestCount r = 1 := by
    unfold BitcoinBackbone.Execution.honestCount
    rw [show (toExecution ω L base advParent).n = n from rfl, Finset.filter_congr hm,
      Finset.filter_eq' (Finset.range n) 0, if_pos (Finset.mem_range.2 hn)]
    rfl
  unfold BitcoinBackbone.Execution.Y
  rw [hc]; rfl

private theorem Z_toExecution {n t : ℕ} (ω : Trace n t) (L : ℕ)
    (base advParent : ℕ → ℕ → BitcoinBackbone.Chain) (r : ℕ) :
    (toExecution ω L base advParent).Z r = if r ≤ L then Z ω r else 0 := rfl

private theorem margin_pos_n_pos {n t : ℕ} {p : unitInterval} (hm : 0 < margin n t p) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    unfold margin at hm
    have : (0 : ℝ) ≤ t * p := mul_nonneg (Nat.cast_nonneg t) p.2.1
    simp at hm; linarith
  · exact h

private theorem expY_le_one (n t : ℕ) (p : unitInterval) :
    (n : ℝ) * p * (1 - (p : ℝ)) ^ (n - 1) ≤ 1 := by
  rw [← integral_roundY n t p]
  have : ∫ ρ, (roundY ρ : ℝ) ∂(roundMeasure n t p) ≤ ∫ _ρ, (1 : ℝ) ∂(roundMeasure n t p) :=
    integral_mono Integrable.of_finite (integrable_const _)
      (fun ρ => by have := roundY_le_one ρ; simp only; exact_mod_cast this)
  simpa using this

private theorem crossing_bound (n t : ℕ) (p : unitInterval) (lam L a : ℕ) (ha : a ≤ L)
    (hm : 0 < margin n t p) (hk : 4 * t * (p : ℝ) ≤ ((lam : ℝ) - 3) * margin n t p) :
    (P n t p).real {ω | ∑ i ∈ Finset.Ioc a L, Y ω i + (a + lam - (L + 1)) ≤
      ∑ i ∈ Finset.Icc a L, Z ω i} ≤ Real.exp (-rate n t p * ((lam : ℝ) + 1)) := by
  set j₀ := a + lam - (L + 1) with hj₀
  set d : ℝ := ((L - a : ℕ) : ℝ) with hd
  have hS : ((Finset.Icc a L).card : ℝ) = d + 1 := by
    rw [Nat.card_Icc, show L + 1 - a = (L - a) + 1 by omega]; push_cast; rfl
  have hT : ((Finset.Ioc a L).card : ℝ) = d := by rw [Nat.card_Ioc]
  set y : ℝ := n * p * (1 - (p : ℝ)) ^ (n - 1) with hy
  set z : ℝ := t * p with hz
  have hy1 : y ≤ 1 := expY_le_one n t p
  have hz0 : 0 ≤ z := mul_nonneg (Nat.cast_nonneg t) p.2.1
  have hmyz : margin n t p = y - z := rfl
  have hnat : lam ≤ (L - a) + j₀ + 1 := by omega
  have hreal : (lam : ℝ) ≤ d + j₀ + 1 := by
    have : ((lam : ℕ) : ℝ) ≤ (((L - a) + j₀ + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at this; simpa [hd] using this
  have hj0 : (0 : ℝ) ≤ j₀ := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hkey : (d + j₀ + 1 + 1) * margin n t p ≤ 2 * ((j₀ : ℝ) + d * y - (d + 1) * z) := by
    have h1 : ((lam : ℝ) - 3) * margin n t p ≤ (d + j₀ - 2) * margin n t p :=
      mul_le_mul_of_nonneg_right (by linarith) hm.le
    rw [hmyz] at h1 ⊢
    nlinarith
  have hε : 0 ≤ (j₀ : ℝ) + ((Finset.Ioc a L).card : ℝ) * y - ((Finset.Icc a L).card : ℝ) * z := by
    rw [hS, hT]
    have : 0 ≤ (d + j₀ + 1 + 1) * margin n t p := by positivity
    linarith
  have h := sets_hoeffding n t p (Finset.Icc a L) (Finset.Ioc a L) Finset.Ioc_subset_Icc_self j₀ hε
  refine h.trans ?_
  rw [hS, hT]
  refine (exp_le_rate _ (margin n t p) _ (d + j₀ + 1) _ (by positivity) (by positivity)
    (by linarith) hm.le (by positivity) hkey).trans ?_
  apply Real.exp_le_exp.2
  have : 0 ≤ rate n t p := by unfold rate; positivity
  change -rate n t p * (d + j₀ + 1 + 1) ≤ -rate n t p * ((lam : ℝ) + 1)
  nlinarith

/-- Typicality of the induced execution (`BitcoinBackbone.Execution.Typical` for every window,
including the windows crossing or beyond the horizon `L`) fails with probability at most
`(L + 1)² exp (-rate (λ + 1))` under honest majority, for `λ ≥ 2` with `4 t p ≤ (λ - 3) margin`. -/
theorem solution (n t : ℕ) (p : unitInterval) (lam L : ℕ)
    (hlam : 2 ≤ lam) (hm : 0 < margin n t p)
    (hk : 4 * t * (p : ℝ) ≤ ((lam : ℝ) - 3) * margin n t p) :
    (P n t p).real {ω | ¬ TypicalTrunc ω lam L} ≤
      ((L : ℝ) + 1) ^ 2 * Real.exp (-rate n t p * ((lam : ℝ) + 1)) := by
  classical
  have hn : 0 < n := margin_pos_n_pos hm
  let G : ℕ → Set (Trace n t) := fun a =>
    {ω | ∑ i ∈ Finset.Ioc a L, Y ω i + (a + lam - (L + 1)) ≤ ∑ i ∈ Finset.Icc a L, Z ω i}
  have hsub : {ω : Trace n t | ¬ TypicalTrunc ω lam L} ⊆
      {ω | ¬ TypicalOn ω lam L} ∪ ⋃ a ∈ Finset.range (L + 1), G a := by
    intro ω hω
    set E := toExecution ω L (fun _ _ => []) (fun _ _ => []) with hE
    have hω' : ¬ E.Typical lam := hω
    simp only [BitcoinBackbone.Execution.Typical, not_forall, not_lt] at hω'
    obtain ⟨a, b, hab, hfail⟩ := hω'
    have hZ : ∀ i, E.Z i = if i ≤ L then Z ω i else 0 := fun i => rfl
    by_cases hb : b ≤ L
    · left
      intro hT
      have h1 := hT a b hab hb
      have e1 : ∑ i ∈ Finset.Icc a b, E.Z i = ∑ i ∈ Finset.Icc a b, Z ω i := by
        apply Finset.sum_congr rfl
        intro i hi; rw [Finset.mem_Icc] at hi; rw [hZ, if_pos (by omega)]
      have e2 : ∑ i ∈ Finset.Ioo a b, E.Y i = ∑ i ∈ Finset.Ioo a b, Y ω i := by
        apply Finset.sum_congr rfl
        intro i hi; rw [Finset.mem_Ioo] at hi
        exact Y_toExecution ω L _ _ i (by omega) (by omega)
      rw [e1, e2] at hfail
      omega
    · have eZ : ∑ i ∈ Finset.Icc a b, E.Z i = ∑ i ∈ Finset.Icc a L, Z ω i := by
        simp only [hZ]
        rw [← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [eZ] at hfail
      by_cases ha : a ≤ L
      · have eY : ∑ i ∈ Finset.Ioo a b, E.Y i =
            ∑ i ∈ Finset.Ioc a L, Y ω i + (b - (L + 1)) := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioo a b) (fun i => i ≤ L)]
          have f1 : (Finset.Ioo a b).filter (fun i => i ≤ L) = Finset.Ioc a L := by
            ext i; simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ioc]; omega
          have f2 : (Finset.Ioo a b).filter (fun i => ¬ i ≤ L) = Finset.Ioo L b := by
            ext i; simp only [Finset.mem_filter, Finset.mem_Ioo]; omega
          rw [f1, f2]
          congr 1
          · apply Finset.sum_congr rfl
            intro i hi; rw [Finset.mem_Ioc] at hi
            exact Y_toExecution ω L _ _ i (by omega) (by omega)
          · rw [Finset.sum_congr rfl (fun i hi => Y_toExecution_after ω L _ _ i hn
              (Finset.mem_Ioo.1 hi).1)]
            simp only [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ioo]
            omega
        rw [eY] at hfail
        right
        simp only [Set.mem_iUnion]
        refine ⟨a, Finset.mem_range.2 (by omega), ?_⟩
        show ∑ i ∈ Finset.Ioc a L, Y ω i + (a + lam - (L + 1)) ≤ ∑ i ∈ Finset.Icc a L, Z ω i
        omega
      · exfalso
        have eY : ∑ i ∈ Finset.Ioo a b, E.Y i = b - a - 1 := by
          rw [Finset.sum_congr rfl (fun i hi => Y_toExecution_after ω L _ _ i hn
            (by have := (Finset.mem_Ioo.1 hi).1; omega))]
          simp
        have : Finset.Icc a L = ∅ := Finset.Icc_eq_empty (by omega)
        rw [this, eY] at hfail
        simp at hfail
        omega
  have hU := typicalOn_failure_le n t p lam L (by omega) hm hk
  set e := Real.exp (-rate n t p * ((lam : ℝ) + 1))
  have he : 0 ≤ e := (Real.exp_pos _).le
  calc (P n t p).real {ω | ¬ TypicalTrunc ω lam L}
      ≤ (P n t p).real ({ω | ¬ TypicalOn ω lam L} ∪ ⋃ a ∈ Finset.range (L + 1), G a) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (P n t p).real {ω | ¬ TypicalOn ω lam L} +
          (P n t p).real (⋃ a ∈ Finset.range (L + 1), G a) := measureReal_union_le _ _
    _ ≤ (L : ℝ) ^ 2 * e + ∑ _a ∈ Finset.range (L + 1), e := by
        gcongr
        refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum ?_)
        intro a ha
        exact crossing_bound n t p lam L a (by simpa [Nat.lt_succ_iff] using ha) hm hk
    _ ≤ ((L : ℝ) + 1) ^ 2 * e := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) L]
