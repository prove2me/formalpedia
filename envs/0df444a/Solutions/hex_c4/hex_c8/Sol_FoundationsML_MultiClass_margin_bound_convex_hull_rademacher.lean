-- Prove2me | solution 1 for FoundationsML.MultiClass.margin_bound_convex_hull_rademacher
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:05:25.039507+00:00
-- url     : https://prove2.me/submissions/cb5b357d-3ea5-441c-880b-0c567628302f

import Mathlib
import Theorems.hex_b4.hex_ef.Thm_FoundationsML_MultiClass_uniform_deviation_lipschitz_cost_family
import Theorems.hex_40.hex_4f.Thm_FoundationsML_MultiClass_margin_cost_dyadic_scale_comparison

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace KPT12Aux

lemma step {n : ℕ} (hn : 0 < n) (φ : ℝ → ℝ) (hφa : Antitone φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hφ1 : ∀ x ≤ 0, 1 ≤ φ x) (L κ C : ℝ) (hL : 0 ≤ L) (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (f : Fin n → ℝ) (p s : ℝ)
    (h : p > (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) * ∑ i, φ (f i / δ) + 2 * κ * L / δ * C +
        Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) + s) :
    p > (⨅ k : ℕ, ((1 / (n : ℝ)) * ∑ i, min (φ (f i / (2⁻¹ : ℝ) ^ (k + 1))) 1 +
        κ * (L * 2 ^ (k + 1)) * C + Real.sqrt (Real.log (k + 1) / n))) + s := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hbddδ : BddBelow (Set.range fun δ : Set.Ioc (0 : ℝ) 1 =>
      (1 / (n : ℝ)) * ∑ i, φ (f i / δ) + 2 * κ * L / δ * C +
        Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n)) := by
    refine ⟨0, ?_⟩; rintro _ ⟨δ, rfl⟩
    have h1 : 0 ≤ (1 / (n : ℝ)) * ∑ i, φ (f i / δ) :=
      mul_nonneg (by positivity) (sum_nonneg fun i _ => hφ0 _)
    have h2 : 0 ≤ 2 * κ * L / δ * C :=
      mul_nonneg (div_nonneg (by positivity) δ.2.1.le) hC
    have h3 := Real.sqrt_nonneg (Real.log (Real.logb 2 (2 / δ)) / n)
    linarith
  obtain ⟨δ, hδ⟩ := exists_lt_of_ciInf_lt (show _ < p - s by linarith)
  have hδ0 : 0 < (δ : ℝ) := δ.2.1
  have hδ1 : (δ : ℝ) ≤ 1 := δ.2.2
  let ψ : ℝ → ℝ := fun x => min (φ x) 1
  have hψa : Antitone ψ := fun a b hab => min_le_min (hφa hab) le_rfl
  have hψ1 : ∀ x ≤ 0, ψ x = 1 := fun x hx => min_eq_right (hφ1 x hx)
  obtain ⟨k, hk1, -, -, h2⟩ := FoundationsML.MultiClass.margin_cost_dyadic_scale_comparison hn L
    (κ / 4 * C) hL (by positivity) ψ hψa hψ1 f δ hδ0 hδ1
  rw [show 4 * (L * 2 ^ k) * (κ / 4 * C) = κ * (L * 2 ^ k) * C by ring,
    show 8 * L / (δ : ℝ) * (κ / 4 * C) = 2 * κ * L / δ * C by ring] at h2
  have hψφ : (1 / (n : ℝ)) * ∑ i, ψ (f i / δ) ≤ (1 / (n : ℝ)) * ∑ i, φ (f i / δ) :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => min_le_left _ _) (by positivity)
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hbddk : BddBelow (Set.range fun k : ℕ =>
      (1 / (n : ℝ)) * ∑ i, min (φ (f i / (2⁻¹ : ℝ) ^ (k + 1))) 1 +
        κ * (L * 2 ^ (k + 1)) * C + Real.sqrt (Real.log (k + 1) / n)) := by
    refine ⟨0, ?_⟩; rintro _ ⟨k, rfl⟩
    have h1 : 0 ≤ (1 / (n : ℝ)) * ∑ i, min (φ (f i / (2⁻¹ : ℝ) ^ (k + 1))) 1 :=
      mul_nonneg (by positivity) (sum_nonneg fun i _ => le_min (hφ0 _) zero_le_one)
    have h2 : 0 ≤ κ * (L * 2 ^ (k + 1)) * C := by positivity
    have h3 := Real.sqrt_nonneg (Real.log (k + 1) / n)
    linarith
  have hle := ciInf_le hbddk k'
  simp only [ψ] at h2 hψφ
  push_cast at h2
  linarith


lemma rat_weights_approx {m : ℕ} (w : Fin m → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    ∃ q : ℕ → Fin m → ℚ, (∀ r i, 0 ≤ q r i) ∧ (∀ r, ∑ i, (q r i : ℝ) = 1) ∧
      ∀ i, Tendsto (fun r => (q r i : ℝ)) atTop (𝓝 (w i)) := by
  have hρ : ∀ (r : ℕ) (i : Fin m), ∃ ρ : ℚ, w i < ρ ∧ (ρ : ℝ) < w i + 1 / ((r : ℝ) + 1) :=
    fun r i => exists_rat_btwn (by have : (0 : ℝ) < 1 / ((r : ℝ) + 1) := by positivity
                                   linarith)
  choose ρ hρ1 hρ2 using hρ
  have hρpos : ∀ r i, (0 : ℝ) < ρ r i := fun r i => lt_of_le_of_lt (hw0 i) (hρ1 r i)
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hw1
    · exact h
  have hsum_pos : ∀ r, (0 : ℝ) < ∑ i, (ρ r i : ℝ) := fun r =>
    sum_pos (fun i _ => hρpos r i) ⟨⟨0, hm⟩, mem_univ _⟩
  have hρlim : ∀ i, Tendsto (fun r => (ρ r i : ℝ)) atTop (𝓝 (w i)) := by
    intro i
    have hup : Tendsto (fun r : ℕ => w i + 1 / ((r : ℝ) + 1)) atTop (𝓝 (w i)) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.const_add (w i); simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun r => (hρ1 r i).le) (fun r => (hρ2 r i).le)
  have hslim : Tendsto (fun r => ∑ i, (ρ r i : ℝ)) atTop (𝓝 1) := by
    rw [← hw1]; exact tendsto_finsetSum _ fun i _ => hρlim i
  refine ⟨fun r i => ρ r i / ∑ i, ρ r i, fun r i => ?_, fun r => ?_, fun i => ?_⟩
  · have h1 : (0 : ℚ) ≤ ρ r i := by exact_mod_cast (hρpos r i).le
    have h2 : (0 : ℚ) ≤ ∑ i, ρ r i := by exact_mod_cast (hsum_pos r).le
    exact div_nonneg h1 h2
  · push_cast
    rw [← sum_div, div_self (hsum_pos r).ne']
  · push_cast
    have := (hρlim i).div hslim one_ne_zero
    rw [div_one] at this
    exact this

/-- sign flip by a fixed pattern is a bijection of sign vectors -/
lemma sum_flip {n : ℕ} (b : Fin n → Bool) (T : (Fin n → Bool) → ℝ) :
    ∑ σ : Fin n → Bool, T (fun i => if b i then σ i else !σ i) = ∑ σ, T σ := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun σ i => if b i then σ i else !σ i
      invFun := fun σ i => if b i then σ i else !σ i
      left_inv := fun σ => by funext i; by_cases h : b i <;> simp [h]
      right_inv := fun σ => by funext i; by_cases h : b i <;> simp [h] }
  exact Fintype.sum_equiv e _ _ fun σ => rfl

lemma sign_flip {s b : Bool} :
    (if s then (1 : ℝ) else -1) * (if b then (1 : ℝ) else -1) =
      if (if b then s else !s) then (1 : ℝ) else -1 := by
  cases s <;> cases b <;> norm_num


lemma lim_Q {S : Type} [MeasurableSpace S] (P : Measure (S × Bool)) [IsProbabilityMeasure P]
    {n : ℕ} (Z : Fin n → S × Bool) (ψ : ℝ → ℝ) (hψc : Continuous ψ) (hψb : ∀ x, |ψ x| ≤ 1)
    (c : ℝ) (fN : ℕ → S → ℝ) (f : S → ℝ) (hm : ∀ N, Measurable (fN N))
    (hlim : ∀ x, Tendsto (fun N => fN N x) atTop (𝓝 (f x)))
    (hQ : ∀ N, ∫ z, ψ ((if z.2 then (1 : ℝ) else -1) * fN N z.1) ∂P ≤
      (1 / (n : ℝ)) * ∑ i, ψ ((if (Z i).2 then (1 : ℝ) else -1) * fN N (Z i).1) + c) :
    ∫ z, ψ ((if z.2 then (1 : ℝ) else -1) * f z.1) ∂P ≤
      (1 / (n : ℝ)) * ∑ i, ψ ((if (Z i).2 then (1 : ℝ) else -1) * f (Z i).1) + c := by
  have hpt : ∀ z : S × Bool, Tendsto (fun N => ψ ((if z.2 then (1 : ℝ) else -1) * fN N z.1))
      atTop (𝓝 (ψ ((if z.2 then (1 : ℝ) else -1) * f z.1))) := fun z =>
    (hψc.tendsto _).comp ((hlim z.1).const_mul _)
  have hy : Measurable fun z : S × Bool => (if z.2 then (1 : ℝ) else -1) :=
    (measurable_of_finite (fun b : Bool => if b then (1 : ℝ) else -1)).comp measurable_snd
  have h1 := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => (1 : ℝ))
    (fun N => (hψc.measurable.comp (hy.mul ((hm N).comp measurable_fst))).aestronglyMeasurable)
    (integrable_const 1)
    (fun N => ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hψb _) (ae_of_all _ hpt)
  have h2 := ((tendsto_finsetSum (univ : Finset (Fin n)) fun i _ => hpt (Z i)).const_mul
    (1 / (n : ℝ))).add_const c
  exact le_of_tendsto_of_tendsto' h1 h2 hQ

lemma rn_pt {S ι : Type} (H : ι → S → ℝ) (B : ℝ) (hB : ∀ j x, |H j x| ≤ B) {n : ℕ}
    (Z : Fin n → S × Bool) (m : ℕ) (h : Fin m → ι) (c : Fin m → ℝ) (hc0 : ∀ j, 0 ≤ c j)
    (hc1 : ∑ j, c j ≤ 1) (σ : Fin n → Bool) :
    |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) *
        ((if (Z i).2 then (1 : ℝ) else -1) * ∑ j, c j * H (h j) (Z i).1)| ≤
      ⨆ j', |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) *
        ((if (Z i).2 then (1 : ℝ) else -1) * H j' (Z i).1)| := by
  set A : ι → ℝ := fun j' => (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) *
        ((if (Z i).2 then (1 : ℝ) else -1) * H j' (Z i).1) with hA
  have heq : (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) *
        ((if (Z i).2 then (1 : ℝ) else -1) * ∑ j, c j * H (h j) (Z i).1) = ∑ j, c j * A (h j) := by
    simp only [hA, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  have hbdd : BddAbove (Set.range fun j' => |A j'|) := by
    refine ⟨|1 / (n : ℝ)| * ∑ _i : Fin n, B, ?_⟩
    rintro _ ⟨j', rfl⟩
    simp only [hA]
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_))
      (abs_nonneg _)
    rw [abs_mul, abs_mul]
    have h1 : |(if σ i then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
    have h2 : |(if (Z i).2 then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
    rw [h1, h2, one_mul, one_mul]; exact hB _ _
  have hsup0 : 0 ≤ ⨆ j', |A j'| := Real.iSup_nonneg fun _ => abs_nonneg _
  rw [heq]
  calc |∑ j, c j * A (h j)| ≤ ∑ j, |c j * A (h j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, c j * ⨆ j', |A j'| := sum_le_sum fun j _ => by
        rw [abs_mul, abs_of_nonneg (hc0 j)]
        exact mul_le_mul_of_nonneg_left (le_ciSup hbdd (h j)) (hc0 j)
    _ = (∑ j, c j) * ⨆ j', |A j'| := by rw [sum_mul]
    _ ≤ 1 * ⨆ j', |A j'| := mul_le_mul_of_nonneg_right hc1 hsup0
    _ = ⨆ j', |A j'| := one_mul _

lemma toReal_le_integral {S : Type} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (s : Set S) (hs : MeasurableSet s) (f : S → ℝ) (hf : Integrable f P)
    (h : ∀ x, s.indicator 1 x ≤ f x) : (P s).toReal ≤ ∫ x, f x ∂P := by
  rw [← measureReal_def, ← integral_indicator_one hs]
  exact integral_mono ((integrable_const (1 : ℝ)).indicator hs) hf h

lemma avg_bound {n : ℕ} (T : (Fin n → Bool) → ℝ) (B : ℝ) (h0 : ∀ σ, 0 ≤ T σ)
    (hB : ∀ σ, T σ ≤ B) : |(2 ^ n : ℝ)⁻¹ * ∑ σ, T σ| ≤ B := by
  rw [abs_of_nonneg (mul_nonneg (by positivity) (sum_nonneg fun σ _ => h0 σ))]
  calc (2 ^ n : ℝ)⁻¹ * ∑ σ, T σ ≤ (2 ^ n : ℝ)⁻¹ * ∑ _σ : Fin n → Bool, B :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => hB σ) (by positivity)
    _ = B := by
        simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        field_simp

end KPT12Aux

open KPT12Aux

theorem solution {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure (S × Bool)) [IsProbabilityMeasure P] (H : ι → S → ℝ)
    (hHm : ∀ j, Measurable (H j)) (hHb : ∃ B : ℝ, ∀ j x, |H j x| ≤ B)
    (φ : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hφa : Antitone φ)
    (hlip : ∀ x y, |φ x - φ y| ≤ L * |x - y|)
    (hind : ∀ x, Set.indicator (Set.Iic (0 : ℝ)) 1 x ≤ φ x)
    (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    let Rn : ℝ := ∫ Z, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * H j (Z i).1|
        ∂(Measure.pi fun _ : Fin n => P)
    let C : Set (S → ℝ) := {f | ∃ fN : ℕ → S → ℝ,
        (∀ x, Tendsto (fun N => fN N x) atTop (𝓝 (f x))) ∧
        ∀ N, ∃ (m : ℕ) (w : Fin m → ℝ) (h : Fin m → S → ℝ),
          (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, h j ∈ Set.range H) ∧ fN N = ∑ j, w j • h j}
    (Measure.pi fun _ : Fin n => P)
      {Z : Fin n → S × Bool | ∃ f ∈ C,
        (P {z | (if z.2 then (1 : ℝ) else -1) * f z.1 ≤ 0}).toReal >
        (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) *
          ∑ i, φ ((if (Z i).2 then (1 : ℝ) else -1) * f (Z i).1 / δ) + 8 * L / δ * Rn +
          Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) + t / Real.sqrt n} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2)) := by
  intro Rn C
  obtain ⟨B, hB⟩ := hHb
  have hφ0 : ∀ x, 0 ≤ φ x := fun x =>
    (Set.indicator_nonneg (fun _ _ => zero_le_one) x).trans (hind x)
  have hφ1 : ∀ x ≤ 0, 1 ≤ φ x := fun x hx => by
    have := hind x; rwa [Set.indicator_of_mem (show x ∈ Set.Iic (0 : ℝ) from hx)] at this
  have hc : ∀ k : ℕ, (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 1) := fun k => by positivity
  have hlip' : ∀ (k : ℕ) (x y : ℝ), |min (φ (x / (2⁻¹ : ℝ) ^ (k + 1))) 1 -
      min (φ (y / (2⁻¹ : ℝ) ^ (k + 1))) 1| ≤ L * 2 ^ (k + 1) * |x - y| := by
    intro k x y
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    simp only [sub_self, abs_zero]
    refine max_le ((hlip _ _).trans (le_of_eq ?_)) (by positivity)
    rw [inv_pow, div_inv_eq_mul, div_inv_eq_mul, ← sub_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (k + 1))]; ring
  have hind' : ∀ (k : ℕ) (x : ℝ), Set.indicator (Set.Iic (0 : ℝ)) 1 x ≤
      min (φ (x / (2⁻¹ : ℝ) ^ (k + 1))) 1 := by
    intro k x
    by_cases hx : x ≤ 0
    · rw [Set.indicator_of_mem (show x ∈ Set.Iic (0 : ℝ) from hx),
        min_eq_right (hφ1 _ (div_nonpos_of_nonpos_of_nonneg hx (hc k).le))]
      simp
    · rw [Set.indicator_of_notMem (show x ∉ Set.Iic (0 : ℝ) from hx)]
      exact le_min (hφ0 _) zero_le_one
  have hL' : ∀ k : ℕ, 0 ≤ L * 2 ^ (k + 1) := fun k => by positivity
  have hRn0 : 0 ≤ Rn := integral_nonneg fun X => mul_nonneg (by positivity)
    (sum_nonneg fun σ _ => Real.iSup_nonneg fun j => abs_nonneg _)
  set ψ : ℕ → ℝ → ℝ := fun k x => min (φ (x / (2⁻¹ : ℝ) ^ (k + 1))) 1 with hψdef
  have hψ01 : ∀ k x, ψ k x ∈ Set.Icc (0 : ℝ) 1 := fun k x =>
    ⟨le_min (hφ0 _) zero_le_one, min_le_right _ _⟩
  have hψc : ∀ k, Continuous (ψ k) := fun k =>
    (LipschitzWith.of_dist_le_mul (K := ⟨L * 2 ^ (k + 1), hL' k⟩) fun x y => by
      rw [Real.dist_eq, Real.dist_eq]; exact hlip' k x y).continuous
  have hψb : ∀ k x, |ψ k x| ≤ 1 := fun k x =>
    abs_le.2 ⟨by linarith [(hψ01 k x).1], (hψ01 k x).2⟩
  have hy : Measurable fun z : S × Bool => (if z.2 then (1 : ℝ) else -1) :=
    (measurable_of_finite (fun b : Bool => if b then (1 : ℝ) else -1)).comp measurable_snd
  -- the countable class of rational convex combinations
  let ι' := Σ m : ℕ, (Fin m → ι) × (Fin m → ℚ)
  have : Nonempty ι' := ⟨⟨0, Fin.elim0, Fin.elim0⟩⟩
  let coef : (a : ι') → Fin a.1 → ℝ := fun a j =>
    |(a.2.2 j : ℝ)| / max 1 (∑ j, |(a.2.2 j : ℝ)|)
  have hcoef0 : ∀ a j, 0 ≤ coef a j := fun a j =>
    div_nonneg (abs_nonneg _) (zero_le_one.trans (le_max_left _ _))
  have hcoef1 : ∀ a, ∑ j, coef a j ≤ 1 := fun a => by
    simp only [coef]
    rw [← sum_div]
    exact div_le_one_of_le₀ (le_max_right _ _) (zero_le_one.trans (le_max_left _ _))
  have hcoefeq : ∀ (m : ℕ) (idx : Fin m → ι) (q : Fin m → ℚ), (∀ j, 0 ≤ q j) →
      ∑ j, (q j : ℝ) = 1 → ∀ j, coef ⟨m, idx, q⟩ j = q j := by
    intro m idx q hq0 hq1 j
    simp only [coef]
    have : ∑ j, |(q j : ℝ)| = 1 := by
      rw [← hq1]; exact sum_congr rfl fun j _ => abs_of_nonneg (by exact_mod_cast hq0 j)
    rw [this, max_self, div_one, abs_of_nonneg (by exact_mod_cast hq0 j)]
  let gfun : ι' → S → ℝ := fun a x => ∑ j, coef a j * H (a.2.1 j) x
  have hgm : ∀ a, Measurable (gfun a) := fun a =>
    Finset.measurable_sum _ fun j _ => measurable_const.mul (hHm _)
  let G : ι' → S × Bool → ℝ := fun a z => (if z.2 then (1 : ℝ) else -1) * gfun a z.1
  have hGm : ∀ a, Measurable (G a) := fun a => hy.mul ((hgm a).comp measurable_fst)
  have hGb : ∀ a z, |G a z| ≤ B := by
    intro a z
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (Classical.arbitrary ι) z.1)
    have h1 : |G a z| = |gfun a z.1| := by
      simp only [G, abs_mul]; split_ifs <;> simp
    rw [h1]
    calc |gfun a z.1| ≤ ∑ j, |coef a j * H (a.2.1 j) z.1| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, coef a j * B := sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_nonneg (hcoef0 a j)]
          exact mul_le_mul_of_nonneg_left (hB _ _) (hcoef0 a j)
      _ = (∑ j, coef a j) * B := by rw [sum_mul]
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right (hcoef1 a) hB0
      _ = B := one_mul B
  have hU := FoundationsML.MultiClass.uniform_deviation_lipschitz_cost_family P G hGm ⟨B, hGb⟩
    ψ (fun k => L * 2 ^ (k + 1)) hL' hψ01 hlip' n hn t ht
  dsimp only at hU
  -- comparison of Rademacher averages
  have hsupB : ∀ (σ : Fin n → Bool) (Z : Fin n → S × Bool), ⨆ j : ι, |(1 / (n : ℝ)) *
      ∑ i, (if σ i then (1 : ℝ) else -1) * H j (Z i).1| ≤ B := by
    intro σ Z
    refine ciSup_le fun j => ?_
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / n)]
    calc 1 / (n : ℝ) * |∑ i, (if σ i then (1 : ℝ) else -1) * H j (Z i).1|
        ≤ 1 / (n : ℝ) * ∑ _i : Fin n, B := by
          refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun i _ => ?_)) (by positivity)
          rw [abs_mul]
          have h1 : |(if σ i then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
          rw [h1, one_mul]; exact hB _ _
      _ = B := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hRnle : (∫ Z, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool, ⨆ a : ι',
      |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * G a (Z i)|
      ∂(Measure.pi fun _ : Fin n => P)) ≤ Rn := by
    refine integral_mono_of_nonneg (ae_of_all _ fun Z => mul_nonneg (by positivity)
      (sum_nonneg fun σ _ => Real.iSup_nonneg fun _ => abs_nonneg _)) ?_
      (ae_of_all _ fun Z => ?_)
    · refine Integrable.of_bound ?_ B (ae_of_all _ fun Z => ?_)
      · refine (measurable_const.mul (Finset.measurable_sum _ fun σ _ =>
          Measurable.iSup fun j => ?_)).aestronglyMeasurable
        have := hHm j
        fun_prop
      · rw [Real.norm_eq_abs]
        exact avg_bound _ B (fun σ => Real.iSup_nonneg fun _ => abs_nonneg _)
          (fun σ => hsupB σ Z)
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ σ : Fin n → Bool, ⨆ a : ι',
            |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * G a (Z i)|
          ≤ ∑ σ : Fin n → Bool, ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) *
              ((if (Z i).2 then (1 : ℝ) else -1) * H j (Z i).1)| :=
            sum_le_sum fun σ _ => ciSup_le fun a =>
              rn_pt H B hB Z a.1 a.2.1 (coef a) (hcoef0 a) (hcoef1 a) σ
        _ = ∑ σ : Fin n → Bool, (fun σ : Fin n → Bool => ⨆ j : ι, |(1 / (n : ℝ)) *
              ∑ i, (if σ i then (1 : ℝ) else -1) * H j (Z i).1|)
              (fun i => if (Z i).2 then σ i else !σ i) := by
            refine sum_congr rfl fun σ _ => ?_
            dsimp only
            refine iSup_congr fun j => ?_
            congr 2
            refine sum_congr rfl fun i _ => ?_
            rw [← mul_assoc, sign_flip]
        _ = _ := sum_flip (fun i => (Z i).2) (fun σ : Fin n → Bool => ⨆ j : ι,
              |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * H j (Z i).1|)
  refine (measure_mono ?_).trans hU
  rintro Z ⟨f, hfC, hf⟩
  by_contra hE
  have hE' : ∀ (a : ι') (k : ℕ), ∫ z, ψ k (G a z) ∂P ≤
      (1 / (n : ℝ)) * ∑ i, ψ k (G a (Z i)) + 2 * (L * 2 ^ (k + 1)) *
        (∫ Z, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool, ⨆ a : ι',
          |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * G a (Z i)|
          ∂(Measure.pi fun _ : Fin n => P)) +
        Real.sqrt (Real.log (k + 1) / n) + t / Real.sqrt n :=
    fun a k => not_lt.1 fun h => hE ⟨a, k, h⟩
  set c : ℕ → ℝ := fun k => 2 * (L * 2 ^ (k + 1)) * Rn + Real.sqrt (Real.log (k + 1) / n) +
    t / Real.sqrt n with hcdef
  have hQrat : ∀ (a : ι') (k : ℕ), ∫ z, ψ k ((if z.2 then (1 : ℝ) else -1) * gfun a z.1) ∂P ≤
      (1 / (n : ℝ)) * ∑ i, ψ k ((if (Z i).2 then (1 : ℝ) else -1) * gfun a (Z i).1) + c k := by
    intro a k
    have h1 := hE' a k
    have h2 := mul_le_mul_of_nonneg_left hRnle (show 0 ≤ 2 * (L * 2 ^ (k + 1)) by
      have := hL' k; positivity)
    simp only [hcdef]
    exact h1.trans (by linarith)
  have hQcomb : ∀ (m : ℕ) (w : Fin m → ℝ) (h : Fin m → S → ℝ), (∀ j, 0 ≤ w j) →
      ∑ j, w j = 1 → (∀ j, h j ∈ Set.range H) → ∀ k,
      ∫ z, ψ k ((if z.2 then (1 : ℝ) else -1) * (∑ j, w j • h j) z.1) ∂P ≤
      (1 / (n : ℝ)) * ∑ i, ψ k ((if (Z i).2 then (1 : ℝ) else -1) * (∑ j, w j • h j) (Z i).1)
        + c k := by
    intro m w h hw0 hw1 hh k
    choose idx hidx using hh
    obtain ⟨q, hq0, hq1, hqlim⟩ := rat_weights_approx w hw0 hw1
    refine lim_Q P Z (ψ k) (hψc k) (hψb k) (c k) (fun r => gfun ⟨m, idx, q r⟩) _
      (fun r => hgm _) (fun x => ?_) (fun r => hQrat _ k)
    have heq : ∀ r, gfun ⟨m, idx, q r⟩ x = ∑ j, (q r j : ℝ) * H (idx j) x := fun r =>
      sum_congr rfl fun j _ => by rw [hcoefeq m idx (q r) (hq0 r) (hq1 r) j]
    simp_rw [heq]
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, ← hidx]
    exact tendsto_finsetSum _ fun j _ => (hqlim j).mul_const _
  obtain ⟨fN, hlim, hfN⟩ := hfC
  choose m w h hw0 hw1 hh hfeq using hfN
  have hmeasN : ∀ N, Measurable (fN N) := fun N => by
    rw [hfeq N, show (∑ j, w N j • h N j) = fun x => ∑ j, (w N j • h N j) x from
      funext fun x => Finset.sum_apply _ _ _]
    refine Finset.measurable_sum _ fun j _ => ?_
    obtain ⟨i, hi⟩ := hh N j
    rw [← hi]; exact (hHm i).const_smul _
  have hQC : ∀ k, ∫ z, ψ k ((if z.2 then (1 : ℝ) else -1) * f z.1) ∂P ≤
      (1 / (n : ℝ)) * ∑ i, ψ k ((if (Z i).2 then (1 : ℝ) else -1) * f (Z i).1) + c k :=
    fun k => lim_Q P Z (ψ k) (hψc k) (hψb k) (c k) fN f hmeasN hlim fun N => by
      rw [hfeq N]; exact hQcomb _ _ _ (hw0 N) (hw1 N) (hh N) k
  have hfm : Measurable f := measurable_of_tendsto_metrizable hmeasN (tendsto_pi_nhds.2 hlim)
  have hp : ∀ k, (P {z | (if z.2 then (1 : ℝ) else -1) * f z.1 ≤ 0}).toReal ≤
      (1 / (n : ℝ)) * ∑ i, ψ k ((if (Z i).2 then (1 : ℝ) else -1) * f (Z i).1) + c k := by
    intro k
    refine (toReal_le_integral P _ (measurableSet_le (hy.mul (hfm.comp measurable_fst))
      measurable_const) (fun z => ψ k ((if z.2 then (1 : ℝ) else -1) * f z.1)) ?_ ?_).trans
      (hQC k)
    · exact Integrable.of_bound ((hψc k).measurable.comp
        (hy.mul (hfm.comp measurable_fst))).aestronglyMeasurable 1
        (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hψb k _)
    · intro z
      have := hind' k ((if z.2 then (1 : ℝ) else -1) * f z.1)
      have e : Set.indicator {z : S × Bool | (if z.2 then (1 : ℝ) else -1) * f z.1 ≤ 0} (1 : S × Bool → ℝ) z =
          Set.indicator (Set.Iic (0 : ℝ)) 1 ((if z.2 then (1 : ℝ) else -1) * f z.1) := by
        by_cases h : (if z.2 then (1 : ℝ) else -1) * f z.1 ≤ 0
        · rw [Set.indicator_of_mem (show z ∈ {z : S × Bool |
            (if z.2 then (1 : ℝ) else -1) * f z.1 ≤ 0} from h),
            Set.indicator_of_mem (Set.mem_Iic.2 h)]
          rfl
        · rw [Set.indicator_of_notMem (show z ∉ {z : S × Bool |
            (if z.2 then (1 : ℝ) else -1) * f z.1 ≤ 0} from h),
            Set.indicator_of_notMem (fun h' => h (Set.mem_Iic.1 h'))]
      exact (le_of_eq e).trans this
  simp_rw [show ∀ x : ℝ, 8 * L / x * Rn = 2 * 4 * L / x * Rn from fun x => by ring] at hf
  have hst := step hn φ hφa hφ0 hφ1 L 4 Rn hL (by norm_num) hRn0
    (fun i => (if (Z i).2 then (1 : ℝ) else -1) * f (Z i).1) _ _ hf
  have hle : (P {z | (if z.2 then (1 : ℝ) else -1) * f z.1 ≤ 0}).toReal - t / Real.sqrt n ≤
      ⨅ k : ℕ, ((1 / (n : ℝ)) * ∑ i, min (φ ((if (Z i).2 then (1 : ℝ) else -1) * f (Z i).1 /
        (2⁻¹ : ℝ) ^ (k + 1))) 1 + 4 * (L * 2 ^ (k + 1)) * Rn +
        Real.sqrt (Real.log (k + 1) / n)) := by
    refine le_ciInf fun k => ?_
    have h1 : (P {z | (if z.2 then (1 : ℝ) else -1) * f z.1 ≤ 0}).toReal ≤
        (1 / (n : ℝ)) * ∑ i, min (φ ((if (Z i).2 then (1 : ℝ) else -1) * f (Z i).1 /
          (2⁻¹ : ℝ) ^ (k + 1))) 1 + (2 * (L * 2 ^ (k + 1)) * Rn +
          Real.sqrt (Real.log (k + 1) / n) + t / Real.sqrt n) := hp k
    have h2 : 2 * (L * 2 ^ (k + 1)) * Rn ≤ 4 * (L * 2 ^ (k + 1)) * Rn := by
      have := hL' k; nlinarith
    linarith
  linarith
