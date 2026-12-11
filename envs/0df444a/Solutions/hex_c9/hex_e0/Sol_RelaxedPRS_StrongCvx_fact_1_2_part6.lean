-- Prove2me | solution 1 for RelaxedPRS.StrongCvx.fact_1_2_part6
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T15:08:35.621339+00:00
-- url     : https://prove2.me/submissions/e4aa95ed-81a0-49da-9694-be65a67454d1

import Mathlib
import Definitions.hex_86.hex_46.Def_RelaxedPRS_StrongCvx_Setting

open scoped InnerProductSpace Topology
open Filter Asymptotics Finset
open RelaxedPRS.StrongCvx (IsPRSRun TPRS)
open ThreeOpSplitting.ConvexRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem prox_finite (f : H → EReal) (hf : IsProperClosedConvex f)
    {γ : ℝ} (P : H → H) (hP : IsProx γ f P) (u : H) : f (P u) ≠ ⊤ := by
  obtain ⟨y, hy⟩ := hf.2.1
  intro he
  have hh := hP u y
  rw [he, EReal.top_add_coe] at hh
  exact (not_lt_of_ge hh) (EReal.add_lt_top hy (EReal.coe_ne_top _))

private theorem prox_support (f : H → EReal) (hf : IsProperClosedConvex f)
    {γ : ℝ} (hγ : 0 < γ) (P : H → H) (hP : IsProx γ f P) (u y : H) (hy : f y ≠ ⊤) :
    2 * ⟪u - P u, y - P u⟫_ℝ ≤ 2 * γ * ((f y).toReal - (f (P u)).toReal) := by
  let x := P u
  let d := y - x
  have hxc := EReal.coe_toReal (prox_finite f hf P hP u) (hf.1 x)
  have hyc := EReal.coe_toReal hy (hf.1 y)
  have hevent : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ (2 * γ) * ((f y).toReal - (f x).toReal) + 2 * ⟪x - u, d⟫_ℝ + t * ‖d‖ ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    let v := x + t • d
    let c := (1 - t) * (f x).toReal + t * (f y).toReal
    have hv : f v ≤ (c : EReal) := by
      have hxmem : (x, (f x).toReal) ∈ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} := by
        change f x ≤ _
        rw [show ((f x).toReal : EReal) = f x from hxc]
      have hymem : (y, (f y).toReal) ∈ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} := by
        change f y ≤ _
        rw [hyc]
      have h := hf.2.2.2 hxmem hymem (sub_nonneg.mpr ht.2.le) ht.1.le
        (show 1 - t + t = 1 by ring)
      change f ((1 - t) • x + t • y) ≤ (c : EReal) at h
      have hv' : v = (1 - t) • x + t • y := by
        dsimp [v, d]
        module
      rwa [hv']
    have hp := (hP u v).trans (add_le_add_left hv _)
    rw [show P u = x from rfl, ← hxc, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hp
    have hnorm : ‖v - u‖ ^ 2 = ‖x - u‖ ^ 2 + 2 * t * ⟪x - u, d⟫_ℝ + t ^ 2 * ‖d‖ ^ 2 := by
      rw [show v - u = (x - u) + t • d by dsimp [v]; abel, norm_add_sq_real,
        real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      ring
    have hscaled := mul_le_mul_of_nonneg_right hp (show 0 ≤ 2 * γ by positivity)
    rw [add_mul, add_mul, div_mul_cancel₀ _ (by positivity),
      div_mul_cancel₀ _ (by positivity), hnorm] at hscaled
    apply nonneg_of_mul_nonneg_right _ ht.1
    dsimp [c] at hscaled
    linarith only [hscaled]
  have hc : Continuous (fun t : ℝ =>
      (2 * γ) * ((f y).toReal - (f x).toReal) + 2 * ⟪x - u, d⟫_ℝ + t * ‖d‖ ^ 2) := by
    fun_prop
  have hlim := ge_of_tendsto hc.continuousAt.continuousWithinAt hevent
  simp only [zero_mul, add_zero] at hlim
  change 2 * ⟪u - x, d⟫_ℝ ≤ _
  rw [← neg_sub x u, inner_neg_left]
  linarith only [hlim]

private theorem reflection_nonexpansive (f : H → EReal) (hf : IsProperClosedConvex f)
    {γ : ℝ} (hγ : 0 < γ) (P : H → H) (hP : IsProx γ f P) (u v : H) :
    ‖RelaxedPRS.StrongCvx.refl P u - RelaxedPRS.StrongCvx.refl P v‖ ≤ ‖u - v‖ := by
  let a := P u - P v
  let b := u - v
  have hu := prox_support f hf hγ P hP u (P v) (prox_finite f hf P hP v)
  have hv := prox_support f hf hγ P hP v (P u) (prox_finite f hf P hP u)
  rw [← neg_sub (P u) (P v), inner_neg_right] at hu
  have hinner : ‖a‖ ^ 2 ≤ ⟪b, a⟫_ℝ := by
    have hd : b - a = (u - P u) - (v - P v) := by dsimp [a, b]; abel
    have he : ⟪b, a⟫_ℝ - ‖a‖ ^ 2 = ⟪u - P u, a⟫_ℝ - ⟪v - P v, a⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, ← inner_sub_left, hd, inner_sub_left]
    change 2 * (-⟪u - P u, a⟫_ℝ) ≤ _ at hu
    change 2 * ⟪v - P v, a⟫_ℝ ≤ _ at hv
    linarith only [he, hu, hv]
  have hrefl : RelaxedPRS.StrongCvx.refl P u - RelaxedPRS.StrongCvx.refl P v =
      (2 : ℝ) • a - b := by
    dsimp [RelaxedPRS.StrongCvx.refl, a, b]
    module
  rw [hrefl]
  have hsq : ‖(2 : ℝ) • a - b‖ ^ 2 ≤ ‖b‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      real_inner_smul_left, real_inner_comm b a]
    linarith only [hinner]
  nlinarith only [hsq, norm_nonneg ((2 : ℝ) • a - b), norm_nonneg b]

private theorem norm_sq_average (a b : H) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖(1 - t) • a + t • b‖ ^ 2 =
      (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 - t * (1 - t) * ‖a - b‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht'), abs_of_nonneg ht]
  ring

private theorem antitone_residual_rate {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n)
    (ha : Antitone r) (hs : Summable r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) * r n ≤ ε := by
  let L := ∑' n, r n
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs.tendsto_sum_tsum_nat (ε / 4) (by positivity)
  filter_upwards [eventually_ge_atTop (2 * N)] with n hn
  have hnN : N ≤ n + 1 := by omega
  have htail : ∑ j ∈ Ico N (n + 1), r j < ε / 2 := by
    have hstart := abs_lt.mp (by simpa [Real.dist_eq] using hN N le_rfl :
      |(∑ j ∈ range N, r j) - L| < ε / 4)
    have hend := abs_lt.mp (by simpa [Real.dist_eq] using hN (n + 1) hnN :
      |(∑ j ∈ range (n + 1), r j) - L| < ε / 4)
    have hsplit := sum_range_add_sum_Ico (f := r) hnN
    linarith only [hstart.1, hend.2, hsplit]
  have hcount : ((n : ℝ) + 1) ≤ 2 * ↑((n + 1) - N) := by
    have hnat : n + 1 ≤ 2 * ((n + 1) - N) := by omega
    exact_mod_cast hnat
  calc
    ((n : ℝ) + 1) * r n ≤ 2 * (↑((n + 1) - N) * r n) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcount (hr n)
    _ ≤ 2 * (∑ j ∈ Ico N (n + 1), r j) := by
      gcongr
      have hb : (∑ _j ∈ Ico N (n + 1), r n) ≤ ∑ j ∈ Ico N (n + 1), r j :=
        sum_le_sum fun j hj => ha (Nat.lt_succ_iff.mp (mem_Ico.mp hj).2)
      simpa using hb
    _ ≤ ε := by linarith only [htail]

theorem solution [CompleteSpace H]
    (f g : H → EReal)
    (hf : IsProperClosedConvex f)
    (hg : IsProperClosedConvex g)
    (γ : ℝ) (hγ : 0 < γ) (Pf Pg : H → H)
    (hPf : IsProx γ f Pf)
    (hPg : IsProx γ g Pg)
    (lam : ℕ → ℝ) (hlam : ∀ k, 0 < lam k ∧ lam k ≤ 1)
    (z : ℕ → H) (hz : IsPRSRun Pf Pg lam z)
    (zs : H) (hzs : TPRS Pf Pg zs = zs)
    (τ : ℝ) (hτ : 0 < τ) (hτle : ∀ j, τ ≤ lam j * (1 - lam j)) :
    (∀ k, ‖TPRS Pf Pg (z k) - z k‖ ^ 2 ≤
      ‖z 0 - zs‖ ^ 2 / (τ * ((k : ℝ) + 1))) ∧
    (fun k : ℕ => ‖TPRS Pf Pg (z k) - z k‖ ^ 2) =o[Filter.atTop]
      (fun k : ℕ => 1 / (τ * ((k : ℝ) + 1))) := by
  let T := TPRS Pf Pg
  let r : ℕ → ℝ := fun n => τ * ‖T (z n) - z n‖ ^ 2
  let e : ℕ → ℝ := fun n => ‖z n - zs‖ ^ 2
  have hT (u v : H) : ‖T u - T v‖ ≤ ‖u - v‖ :=
    (reflection_nonexpansive f hf hγ Pf hPf _ _).trans
      (reflection_nonexpansive g hg hγ Pg hPg _ _)
  have hr (n : ℕ) : 0 ≤ r n := mul_nonneg hτ.le (sq_nonneg _)
  have hanti : Antitone r := by
    apply antitone_nat_of_succ_le
    intro n
    have hleft : T (z n) - z (n + 1) = (1 - lam n) • (T (z n) - z n) := by
      rw [hz n]
      change T (z n) - ((1 - lam n) • z n + lam n • T (z n)) = _
      module
    have hright : z (n + 1) - z n = lam n • (T (z n) - z n) := by
      rw [hz n]
      change (1 - lam n) • z n + lam n • T (z n) - z n = _
      module
    have hnorm : ‖T (z (n + 1)) - z (n + 1)‖ ≤ ‖T (z n) - z n‖ := calc
      _ ≤ ‖T (z (n + 1)) - T (z n)‖ + ‖T (z n) - z (n + 1)‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ ‖z (n + 1) - z n‖ + ‖T (z n) - z (n + 1)‖ :=
        add_le_add_left (hT _ _) _
      _ = _ := by
        rw [hleft, hright, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (hlam n).1.le, abs_of_nonneg (sub_nonneg.mpr (hlam n).2)]
        ring
    dsimp only [r]
    gcongr
  have hstep (n : ℕ) : e (n + 1) + r n ≤ e n := by
    have hsplit : z (n + 1) - zs = (1 - lam n) • (z n - zs) + lam n • (T (z n) - zs) := by
      rw [hz n]
      change (1 - lam n) • z n + lam n • T (z n) - zs = _
      module
    have hnorm : ‖T (z n) - zs‖ ≤ ‖z n - zs‖ := by
      simpa only [T, hzs] using hT (z n) zs
    have hs : ‖T (z n) - zs‖ ^ 2 ≤ ‖z n - zs‖ ^ 2 := by gcongr
    have hdiff : (z n - zs) - (T (z n) - zs) = z n - T (z n) := by abel
    dsimp only [e, r]
    rw [hsplit, norm_sq_average _ _ _ (hlam n).1.le (hlam n).2, hdiff, norm_sub_rev (z n) (T (z n))]
    linarith only [mul_le_mul_of_nonneg_left hs (hlam n).1.le,
      mul_le_mul_of_nonneg_right (hτle n) (sq_nonneg ‖T (z n) - z n‖)]
  have hpartial (n : ℕ) : (∑ j ∈ range n, r j) + e n ≤ e 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ]; linarith only [ih, hstep n]
  have hbound (n : ℕ) : ∑ j ∈ range n, r j ≤ e 0 :=
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hpartial n)
  have hdpos (n : ℕ) : 0 < τ * ((n : ℝ) + 1) := by positivity
  constructor
  · intro n
    apply (le_div_iff₀ (hdpos n)).mpr
    have hb : (∑ _j ∈ range (n + 1), r n) ≤ ∑ j ∈ range (n + 1), r j :=
      sum_le_sum fun j hj => hanti (Nat.lt_succ_iff.mp (mem_range.mp hj))
    have hc : ((n : ℝ) + 1) * r n ≤ e 0 := by simpa using hb.trans (hbound (n + 1))
    dsimp only [r, e] at hc
    calc
      _ = ((n : ℝ) + 1) * (τ * ‖T (z n) - z n‖ ^ 2) := by ring
      _ ≤ _ := hc
  · apply isLittleO_iff.mpr
    intro ε hε
    filter_upwards [antitone_residual_rate hr hanti (summable_of_sum_range_le hr hbound) ε hε]
      with n hn
    change ‖‖T (z n) - z n‖ ^ 2‖ ≤ ε * ‖1 / (τ * ((n : ℝ) + 1))‖
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity), mul_one_div]
    apply (le_div_iff₀ (hdpos n)).mpr
    calc
      _ = ((n : ℝ) + 1) * r n := by dsimp only [r]; ring
      _ ≤ _ := hn
