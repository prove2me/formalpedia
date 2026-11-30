-- Prove2me | solution 1 for FoundationsML.MultiClass.neural_network_margin_bound_adaptive_weights
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:45:36.676371+00:00
-- url     : https://prove2.me/submissions/e9ca229b-8c78-48b4-94da-df49fa7d2d6c

import Mathlib
import Theorems.hex_c9.hex_0f.Thm_FoundationsML_MultiClass_neural_network_margin_bound_zero_sigmoid

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace KPT14FAux


lemma pow_tsum (c : ℤ → ENNReal) : ∀ l : ℕ, ∑' k : Fin l → ℤ, ∏ j, c (k j) = (∑' z, c z) ^ l
  | 0 => by simp [tsum_fintype]
  | l + 1 => by
    rw [← (Fin.consEquiv (fun _ : Fin (l+1) => ℤ)).tsum_eq]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    calc _ = ∑' a, ∑' b : Fin l → ℤ, c a * ∏ j, c (b j) := ENNReal.tsum_prod
      _ = _ := by
        simp_rw [ENNReal.tsum_mul_left, pow_tsum c l, ENNReal.tsum_mul_right, pow_succ']

noncomputable def kc (W : ℝ) : ℤ := if 1/2 ≤ W ∧ W < 2 then 1 else ⌊Real.logb 2 W⌋ + 1

lemma rp (x : ℝ) (hx : 0 < x) : (2:ℝ) ^ Real.logb 2 x = x := Real.rpow_logb (by norm_num) (by norm_num) hx

lemma x_lt (W : ℝ) (hW : 0 < W) (h : W < 1/2) : Real.logb 2 W < -1 := by
  by_contra hc; push Not at hc
  have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hc
  rw [rp W hW, Real.rpow_neg_one] at this; linarith

lemma x_ge (W : ℝ) (hW : 0 < W) (h : 2 ≤ W) : 1 ≤ Real.logb 2 W := by
  by_contra hc; push Not at hc
  have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hc
  rw [rp W hW, Real.rpow_one] at this; linarith

lemma kc_ne (W : ℝ) (hW : 0 < W) : kc W ≠ 0 := by
  unfold kc
  split_ifs with h
  · norm_num
  · rw [not_and_or, not_le, not_lt] at h
    rcases h with h | h
    · have hx := x_lt W hW h
      have : ⌊Real.logb 2 W⌋ < -1 := by
        rw [Int.floor_lt]; push_cast; exact hx
      omega
    · have hx := x_ge W hW h
      have : 1 ≤ ⌊Real.logb 2 W⌋ := by rw [Int.le_floor]; push_cast; exact hx
      omega

lemma kc_bounds (W : ℝ) (hW : 0 < W) : W ≤ (2:ℝ) ^ (kc W) ∧ (2:ℝ) ^ (kc W) ≤ 4 * W := by
  unfold kc
  split_ifs with h
  · simp only [zpow_one]; constructor <;> linarith [h.1, h.2]
  · set x := Real.logb 2 W
    have hW' : W = (2:ℝ) ^ x := (rp W hW).symm
    rw [← Real.rpow_intCast]; push_cast
    constructor
    · rw [hW']
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.lt_floor_add_one x).le
    · have h2 : (2:ℝ) ^ ((⌊x⌋:ℝ) + 1) ≤ 2 ^ (x + 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Int.floor_le x])
      rw [Real.rpow_add (by norm_num : (0:ℝ) < 2) x 2, ← hW'] at h2
      norm_num at h2; linarith

lemma kc_log (W : ℝ) (hW : 0 < W) : |((kc W : ℤ) : ℝ)| + 1 ≤ 2 + |Real.logb 2 W| := by
  unfold kc
  split_ifs with h
  · norm_num
  · rw [not_and_or, not_le, not_lt] at h
    set x := Real.logb 2 W
    rcases h with h | h
    · have hx := x_lt W hW h
      have hm : ⌊x⌋ < -1 := by rw [Int.floor_lt]; push_cast; exact hx
      have hm' : ((⌊x⌋:ℤ):ℝ) ≤ -2 := by exact_mod_cast (by omega : ⌊x⌋ ≤ -2)
      have h3 := Int.sub_one_lt_floor x
      push_cast
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      linarith
    · have hx := x_ge W hW h
      have h3 := Int.floor_le x
      have hm : (1:ℝ) ≤ ((⌊x⌋:ℤ):ℝ) := by exact_mod_cast (Int.le_floor.mpr (by push_cast; exact hx))
      push_cast
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      linarith

lemma sq_sum {κ : Type} (s : Finset κ) (b : κ → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ∑ i ∈ s, b i ^ 2 ≤ (∑ i ∈ s, b i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have := sum_nonneg (fun i (_ : i ∈ s) => hb i)
    nlinarith [hb a]


lemma zsum (α : ℝ) (hα : 1 < α) :
    let s : ℝ := ∑' k : ℕ, ((k:ℝ) + 1) ^ (-α)
    Summable (fun k : ℕ => ((k:ℝ) + 1) ^ (-α)) ∧ 1 ≤ s ∧
    ∑' z : ℤ, (if z = 0 then 0 else ENNReal.ofReal ((|(z:ℝ)| + 1) ^ (-α))) =
      ENNReal.ofReal (2 * (s - 1)) := by
  intro s
  have hsum : Summable (fun k : ℕ => ((k:ℝ)+1)^(-α)) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -α < -1))
    simpa [Nat.cast_add, Nat.cast_one] using this
  have hz := hsum.tsum_eq_zero_add
  have hs1 : 1 ≤ s := by
    show 1 ≤ ∑' k : ℕ, ((k:ℝ)+1)^(-α)
    rw [hz]; simp only [Nat.cast_zero, zero_add, Real.one_rpow]
    have : (0:ℝ) ≤ ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) + 1) ^ (-α) := tsum_nonneg (fun k => by positivity)
    linarith
  refine ⟨hsum, hs1, ?_⟩
  rw [← Equiv.intEquivNatSumNat.symm.tsum_eq, Summable.tsum_sum ENNReal.summable ENNReal.summable]
  have h1 : ∀ m : ℕ, (fun z : ℤ => (if z = 0 then (0:ENNReal) else ENNReal.ofReal ((|(z:ℝ)| + 1) ^ (-α))))
      (Equiv.intEquivNatSumNat.symm (Sum.inl m)) =
      if m = 0 then 0 else ENNReal.ofReal (((m:ℝ)+1)^(-α)) := by
    intro m
    show (if (m:ℤ) = 0 then (0:ENNReal) else ENNReal.ofReal ((|((m:ℤ):ℝ)| + 1) ^ (-α))) = _
    simp
  have h2 : ∀ m : ℕ, (fun z : ℤ => (if z = 0 then (0:ENNReal) else ENNReal.ofReal ((|(z:ℝ)| + 1) ^ (-α))))
      (Equiv.intEquivNatSumNat.symm (Sum.inr m)) = ENNReal.ofReal (((m:ℝ)+1+1)^(-α)) := by
    intro m
    show (if Int.negSucc m = 0 then (0:ENNReal) else ENNReal.ofReal ((|((Int.negSucc m : ℤ):ℝ)| + 1) ^ (-α))) = _
    rw [if_neg (Int.negSucc_ne_zero m)]
    congr 2
    rw [Int.cast_negSucc, abs_neg]; push_cast
    rw [abs_of_nonneg (by positivity)]
  simp only [h1, h2]
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.add_one_ne_zero, if_false, Nat.cast_add, Nat.cast_one, if_true, zero_add]
  have hT : ENNReal.ofReal s = 1 + ∑' m : ℕ, ENNReal.ofReal (((m:ℝ)+1+1)^(-α)) := by
    show ENNReal.ofReal (∑' k : ℕ, ((k:ℝ)+1)^(-α)) = _
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum, tsum_eq_zero_add' ENNReal.summable]
    simp
  have hT2 : ∑' m : ℕ, ENNReal.ofReal (((m:ℝ)+1+1)^(-α)) = ENNReal.ofReal (s - 1) := by
    rw [ENNReal.ofReal_sub s zero_le_one, ENNReal.ofReal_one]
    exact ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top (by rw [add_comm]; exact hT.symm)
  rw [hT2, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, two_mul]

end KPT14FAux

theorem solution {S ι N : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure (S × Bool)) [IsProbabilityMeasure P] (H : ι → S → ℝ)
    (hHm : ∀ j, Measurable (H j)) (hHb : ∃ B : ℝ, ∀ j x, |H j x| ≤ B)
    (σ : ℕ → ℝ → ℝ) (Lσ : ℕ → ℝ) (hLσ : ∀ j, 0 ≤ Lσ j)
    (hσ0 : ∀ j, σ j 0 = 0) (hσL : ∀ j u v, |σ j u - σ j v| ≤ Lσ j * |u - v|)
    (Hf : (ℕ → ℝ) → ℕ → Set (S → ℝ)) (hHf0 : ∀ A, Hf A 0 = Set.range H)
    (hHf : ∀ A j, Hf A (j + 1) = {f | ∃ (m : ℕ) (w : Fin m → ℝ) (h : Fin m → S → ℝ),
        ∑ i, |w i| ≤ A (j + 1) ∧ (∀ i, h i ∈ Hf A j) ∧
          f = fun x => σ (j + 1) (∑ i, w i * h i x)} ∪ Hf A j)
    (net : N → S → ℝ) (depth : N → ℕ) (W : N → ℕ → ℝ) (hW : ∀ f j, 0 < W f j)
    (hnet : ∀ (f : N) (A : ℕ → ℝ), (∀ j, 0 ≤ A j) →
      (∀ j ∈ Finset.Icc 1 (depth f), W f j ≤ A j) → net f ∈ Hf A (depth f))
    (φ : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hφa : Antitone φ)
    (hlip : ∀ x y, |φ x - φ y| ≤ L * |x - y|)
    (hind : ∀ x, Set.indicator (Set.Iic (0 : ℝ)) 1 x ≤ φ x)
    (α : ℝ) (hα : 1 < α) (hζ : ∑' k : ℕ, ((k : ℝ) + 1) ^ (-α) < 3 / 2)
    (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    let Gn : ℝ := ∫ Z, (∫ g, ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, g i * H j (Z i).1|
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) ∂(Measure.pi fun _ : Fin n => P)
    let Λ : N → ℝ := fun f => ∏ j ∈ range (depth f), (8 * Lσ (j + 1) * W f (j + 1) + 1)
    let Γ : N → ℝ := fun f => ∑ j ∈ range (depth f),
      Real.sqrt (α / 2 * Real.log (2 + |Real.logb 2 (W f (j + 1))|))
    (Measure.pi fun _ : Fin n => P)
      {Z : Fin n → S × Bool | ∃ f : N,
        (P {z | (if z.2 then (1 : ℝ) else -1) * net f z.1 ≤ 0}).toReal >
        (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) *
          ∑ i, φ ((if (Z i).2 then (1 : ℝ) else -1) * net f (Z i).1 / δ) +
          2 * Real.sqrt (2 * Real.pi) * L / δ * Λ f * Gn +
          Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) + (Γ f + t + 2) / Real.sqrt n} ≤
      ENNReal.ofReal (2 * (3 - 2 * ∑' k : ℕ, ((k : ℝ) + 1) ^ (-α))⁻¹ * Real.exp (-2 * t ^ 2)) := by
  intro Gn Λ Γ
  classical
  obtain ⟨hsum, hs1, hcsum⟩ := KPT14FAux.zsum α hα
  set s : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) ^ (-α) with hsdef
  set μ := Measure.pi fun _ : Fin n => P
  let c : ℤ → ENNReal := fun z => if z = 0 then 0 else ENNReal.ofReal ((|(z:ℝ)| + 1) ^ (-α))
  let a : ℤ → ℝ := fun z => Real.sqrt (α / 2 * Real.log (|(z:ℝ)| + 1))
  have ha0 : ∀ z, 0 ≤ a z := fun z => Real.sqrt_nonneg _
  have hGn : 0 ≤ Gn := integral_nonneg fun Z => integral_nonneg fun g =>
    Real.iSup_nonneg fun j => abs_nonneg _
  have hφ0 : ∀ x, 0 ≤ φ x := fun x =>
    (Set.indicator_nonneg (fun _ _ => zero_le_one) x).trans (hind x)
  -- the bad event of a network
  let bad : N → (Fin n → S × Bool) → Prop := fun f Z =>
    (P {z | (if z.2 then (1 : ℝ) else -1) * net f z.1 ≤ 0}).toReal >
        (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) *
          ∑ i, φ ((if (Z i).2 then (1 : ℝ) else -1) * net f (Z i).1 / δ) +
          2 * Real.sqrt (2 * Real.pi) * L / δ * Λ f * Gn +
          Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) + (Γ f + t + 2) / Real.sqrt n
  let E : (Σ l : ℕ, Fin l → ℤ) → Set (Fin n → S × Bool) := fun p =>
    {Z | ∃ f, depth f = p.1 ∧ (∀ j : Fin p.1, KPT14FAux.kc (W f (j.1 + 1)) = p.2 j) ∧ bad f Z}
  have hsub : {Z | ∃ f, bad f Z} ⊆ ⋃ p, E p := by
    rintro Z ⟨f, hf⟩
    exact Set.mem_iUnion.mpr ⟨⟨depth f, fun j => KPT14FAux.kc (W f (j.1 + 1))⟩, f, rfl,
      fun j => rfl, hf⟩
  set C : ENNReal := ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2)) with hC
  have hE : ∀ p, μ (E p) ≤ C * ∏ j, c (p.2 j) := by
    rintro ⟨l, k⟩
    by_cases hk : ∃ j, k j = 0
    · obtain ⟨j, hj⟩ := hk
      have : E ⟨l, k⟩ = ∅ := by
        ext Z
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨f, -, hfk, -⟩
        exact KPT14FAux.kc_ne _ (hW f _) ((hfk j).trans hj)
      rw [this, measure_empty]; exact bot_le
    push Not at hk
    let A : ℕ → ℝ := fun i => if h : 1 ≤ i ∧ i ≤ l then (2:ℝ) ^ (k ⟨i - 1, by omega⟩) else 1
    have hA : ∀ i, 0 ≤ A i := fun i => by
      simp only [A]; split_ifs <;> positivity
    set t' : ℝ := t + ∑ j, a (k j) with ht'
    have ht'0 : 0 < t' := by
      have := sum_nonneg (fun j (_ : j ∈ (univ : Finset (Fin l))) => ha0 (k j)); linarith
    have hT := FoundationsML.MultiClass.neural_network_margin_bound_zero_sigmoid P H hHm hHb σ Lσ A
      hLσ hA hσ0 hσL (Hf A) (hHf0 A) (hHf A) φ L hL hφa hlip hind l n hn t' ht'0
    refine le_trans (measure_mono ?_) (hT.trans ?_)
    · rintro Z ⟨f, hdl, hfk, hbad⟩
      change depth f = l at hdl
      change ∀ j : Fin l, KPT14FAux.kc (W f (j.1 + 1)) = k j at hfk
      have hAf : ∀ i, 1 ≤ i → i ≤ l → A i = (2:ℝ) ^ (KPT14FAux.kc (W f i)) := by
        intro i h1 h2
        simp only [A, dif_pos (And.intro h1 h2)]
        have := hfk ⟨i - 1, by omega⟩
        simp only [show i - 1 + 1 = i by omega] at this
        rw [this]
      refine ⟨net f, ?_, ?_⟩
      · have := hnet f A hA (fun j hj => by
          rw [Finset.mem_Icc] at hj
          rw [hAf j hj.1 (by omega)]
          exact (KPT14FAux.kc_bounds _ (hW f j)).1)
        rwa [hdl] at this
      · -- compare thresholds
        have hprod : (∏ j ∈ range l, (2 * Lσ (j + 1) * A (j + 1) + 1)) ≤ Λ f := by
          show _ ≤ ∏ j ∈ range (depth f), (8 * Lσ (j + 1) * W f (j + 1) + 1)
          rw [hdl]
          refine Finset.prod_le_prod (fun j _ => by have := hA (j+1); have := hLσ (j+1); positivity)
            (fun j hj => ?_)
          rw [Finset.mem_range] at hj
          rw [hAf (j+1) (by omega) (by omega)]
          have h4 := (KPT14FAux.kc_bounds _ (hW f (j+1))).2
          have := hLσ (j+1)
          nlinarith
        have hGam : ∑ j, a (k j) ≤ Γ f := by
          have e1 : ∑ j, a (k j) = ∑ j : Fin l, a (KPT14FAux.kc (W f (j.1 + 1))) :=
            Finset.sum_congr rfl (fun j _ => by rw [hfk j])
          rw [e1, Fin.sum_univ_eq_sum_range (fun i => a (KPT14FAux.kc (W f (i + 1)))) l]
          show _ ≤ ∑ j ∈ range (depth f), _
          rw [hdl]
          refine Finset.sum_le_sum (fun j _ => Real.sqrt_le_sqrt ?_)
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          exact Real.log_le_log (by positivity) (KPT14FAux.kc_log _ (hW f (j+1)))
        have hbdd : BddBelow (Set.range fun δ : Set.Ioc (0:ℝ) 1 => ((1 / (n : ℝ)) *
            ∑ i, φ ((if (Z i).2 then (1 : ℝ) else -1) * net f (Z i).1 / δ) +
            2 * Real.sqrt (2 * Real.pi) * L / δ *
              (∏ j ∈ range l, (2 * Lσ (j + 1) * A (j + 1) + 1)) * Gn +
            Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) := by
          refine ⟨0, ?_⟩
          rintro _ ⟨δ, rfl⟩
          have hδ : (0:ℝ) < δ := δ.2.1
          have hpr : 0 ≤ ∏ j ∈ range l, (2 * Lσ (j + 1) * A (j + 1) + 1) :=
            Finset.prod_nonneg (fun j _ => by have := hA (j+1); have := hLσ (j+1); positivity)
          have := sum_nonneg (fun i (_ : i ∈ (univ : Finset (Fin n))) =>
            hφ0 ((if (Z i).2 then (1 : ℝ) else -1) * net f (Z i).1 / δ))
          positivity
        have hinf : (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) *
            ∑ i, φ ((if (Z i).2 then (1 : ℝ) else -1) * net f (Z i).1 / δ) +
            2 * Real.sqrt (2 * Real.pi) * L / δ *
              (∏ j ∈ range l, (2 * Lσ (j + 1) * A (j + 1) + 1)) * Gn +
            Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) ≤
            (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) *
            ∑ i, φ ((if (Z i).2 then (1 : ℝ) else -1) * net f (Z i).1 / δ) +
            2 * Real.sqrt (2 * Real.pi) * L / δ * Λ f * Gn +
            Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) :=
          ciInf_mono hbdd (fun δ : Set.Ioc (0:ℝ) 1 => by
          have hδ : (0:ℝ) < δ := δ.2.1
          have : 2 * Real.sqrt (2 * Real.pi) * L / δ *
              (∏ j ∈ range l, (2 * Lσ (j + 1) * A (j + 1) + 1)) * Gn ≤
              2 * Real.sqrt (2 * Real.pi) * L / δ * Λ f * Gn := by
            apply mul_le_mul_of_nonneg_right _ hGn
            apply mul_le_mul_of_nonneg_left hprod
            positivity
          beta_reduce
          linarith)
        have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
        have hdiv : (t' + 2) / Real.sqrt n ≤ (Γ f + t + 2) / Real.sqrt n :=
          div_le_div_of_nonneg_right (by linarith) hsq.le
        have hb : bad f Z := hbad
        simp only [bad, gt_iff_lt] at hb
        simp only [gt_iff_lt]
        linarith
    · -- probability arithmetic
      have hprodc : ∏ j, c (k j) = ENNReal.ofReal (∏ j, (|((k j : ℤ) : ℝ)| + 1) ^ (-α)) := by
        rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => by positivity)]
        exact Finset.prod_congr rfl (fun j _ => by simp only [c, if_neg (hk j)])
      rw [hprodc, hC, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hpe : ∏ j, (|((k j : ℤ) : ℝ)| + 1) ^ (-α) =
          Real.exp (∑ j, Real.log (|((k j : ℤ) : ℝ)| + 1) * (-α)) := by
        rw [Real.exp_sum]
        exact Finset.prod_congr rfl (fun j _ => Real.rpow_def_of_pos (by positivity) _)
      rw [hpe, mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      have hsq := KPT14FAux.sq_sum (univ : Finset (Fin l)) (fun j => a (k j)) (fun j => ha0 _)
      have hai : ∀ j, a (k j) ^ 2 = α / 2 * Real.log (|((k j : ℤ) : ℝ)| + 1) := fun j =>
        Real.sq_sqrt (mul_nonneg (by linarith) (Real.log_nonneg (by linarith [abs_nonneg ((k j : ℤ) : ℝ)])))
      simp only [hai] at hsq
      have hS := sum_nonneg (fun j (_ : j ∈ (univ : Finset (Fin l))) => ha0 (k j))
      have e2 : ∑ j, Real.log (|((k j : ℤ) : ℝ)| + 1) * (-α) =
          -2 * ∑ j : Fin l, α / 2 * Real.log (|((k j : ℤ) : ℝ)| + 1) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [e2]
      nlinarith
  have hfin : μ {Z | ∃ f, bad f Z} ≤ C * ENNReal.ofReal ((3 - 2 * s)⁻¹) := by
    calc μ {Z | ∃ f, bad f Z} ≤ μ (⋃ p, E p) := measure_mono hsub
      _ ≤ ∑' p, μ (E p) := measure_iUnion_le _
      _ ≤ ∑' p : (Σ l : ℕ, Fin l → ℤ), C * ∏ j, c (p.2 j) := ENNReal.tsum_le_tsum hE
      _ = ∑' l : ℕ, ∑' k : Fin l → ℤ, C * ∏ j, c (k j) := ENNReal.tsum_sigma' _
      _ = ∑' l : ℕ, C * (ENNReal.ofReal (2 * (s - 1))) ^ l := by
          congr 1; ext l
          rw [ENNReal.tsum_mul_left, KPT14FAux.pow_tsum c l]
          show C * (∑' z : ℤ, (if z = 0 then 0 else ENNReal.ofReal ((|(z:ℝ)| + 1) ^ (-α)))) ^ l = _
          rw [hcsum]
      _ = C * ENNReal.ofReal ((3 - 2 * s)⁻¹) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
          congr 1
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith),
            ← ENNReal.ofReal_inv_of_pos (by linarith)]
          congr 2; ring
  refine hfin.trans (le_of_eq ?_)
  rw [hC, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring
