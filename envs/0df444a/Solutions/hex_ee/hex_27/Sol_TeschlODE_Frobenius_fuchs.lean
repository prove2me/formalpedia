-- Prove2me | solution 1 for TeschlODE.Frobenius.fuchs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T09:21:55.661233+00:00
-- url     : https://prove2.me/submissions/ce61638a-9b21-4aa6-bc8b-d78f353d8de5

import Mathlib
import Definitions.hex_93.hex_77.Def_TeschlODE_Frobenius_slitDisc
import Definitions.hex_15.hex_da.Def_TeschlODE_Frobenius_IsSolution
import Definitions.hex_ae.hex_ca.Def_TeschlODE_Frobenius_charExponents

-- ===== Lib =====
open Complex Filter Topology

namespace FrobAux

/-- coefficient growth condition: `|c_n| ρ^n` bounded for every `0 < ρ < R`. -/
def Bnd (c : ℕ → ℂ) (R : ENNReal) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ENNReal.ofReal ρ < R → ∃ C, ∀ n, ‖c n‖ * ρ ^ n ≤ C

lemma exists_between_real {R : ENNReal} {x : ℝ} (hx : ENNReal.ofReal x < R) :
    ∃ ρ : ℝ, x < ρ ∧ ENNReal.ofReal ρ < R := by
  obtain ⟨y, hxy, hyR⟩ := exists_between hx
  have hy : y ≠ ⊤ := ne_top_of_lt hyR
  refine ⟨y.toReal, ?_, by rwa [ENNReal.ofReal_toReal hy]⟩
  rcases le_or_gt 0 x with h0 | h0
  · exact (ENNReal.ofReal_lt_iff_lt_toReal h0 hy).mp hxy
  · exact lt_of_lt_of_le h0 ENNReal.toReal_nonneg

lemma mem_eball_iff {R : ENNReal} {z : ℂ} : z ∈ Metric.eball (0 : ℂ) R ↔ ENNReal.ofReal ‖z‖ < R := by
  rw [Metric.mem_eball, edist_eq_enorm_sub, sub_zero, ← ofReal_norm]

lemma exists_rho {R : ENNReal} {z : ℂ} (hz : z ∈ Metric.eball (0 : ℂ) R) :
    ∃ ρ : ℝ, ‖z‖ < ρ ∧ ENNReal.ofReal ρ < R :=
  exists_between_real (mem_eball_iff.mp hz)

lemma Bnd.summable {c : ℕ → ℂ} {R : ENNReal} (hc : Bnd c R) (k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρR : ENNReal.ofReal ρ < R) : Summable (fun n : ℕ => (n : ℝ) ^ k * ‖c n‖ * ρ ^ n) := by
  obtain ⟨ρ', hρρ', hρ'R⟩ := exists_between_real hρR
  have hρ'0 : 0 < ρ' := lt_of_le_of_lt hρ hρρ'
  obtain ⟨C, hC⟩ := hc ρ' hρ'0 hρ'R
  have ht : ‖ρ / ρ'‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hρ hρ'0.le), div_lt_one hρ'0]; exact hρρ'
  have hs := (summable_pow_mul_geometric_of_norm_lt_one k ht).mul_left C
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
  have h1 : ‖c n‖ * ρ ^ n = (‖c n‖ * ρ' ^ n) * (ρ / ρ') ^ n := by
    rw [div_pow]; field_simp
  rw [mul_assoc, h1]
  calc (n : ℝ) ^ k * ((‖c n‖ * ρ' ^ n) * (ρ / ρ') ^ n)
      ≤ (n : ℝ) ^ k * (C * (ρ / ρ') ^ n) := by
        gcongr
        exact hC n
    _ = C * ((n : ℝ) ^ k * (ρ / ρ') ^ n) := by ring

lemma Bnd.of_summable {c : ℕ → ℂ} {R : ENNReal}
    (h : ∀ ρ : ℝ, 0 < ρ → ENNReal.ofReal ρ < R → Summable (fun n => ‖c n‖ * ρ ^ n)) : Bnd c R := by
  intro ρ hρ hρR
  exact ⟨_, fun n => (h ρ hρ hρR).le_tsum n
    (fun j _ => mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le _))⟩

lemma Bnd.mono {c d : ℕ → ℂ} {R : ENNReal} (hc : Bnd c R) (K : ℕ) (A B : ℝ)
    (h : ∀ n : ℕ, ‖d n‖ ≤ A * ‖c n‖ + B * ((n : ℝ) ^ K * ‖c n‖)) : Bnd d R := by
  refine Bnd.of_summable fun ρ hρ hρR => ?_
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (((hc.summable 0 hρ.le hρR).mul_left A).add ((hc.summable K hρ.le hρR).mul_left B))
  calc ‖d n‖ * ρ ^ n ≤ (A * ‖c n‖ + B * ((n : ℝ) ^ K * ‖c n‖)) * ρ ^ n := by
        gcongr; exact h n
    _ = _ := by simp only [pow_zero, one_mul]; ring

lemma Bnd.smul {c : ℕ → ℂ} {R : ENNReal} (hc : Bnd c R) (a : ℂ) : Bnd (fun n => a * c n) R :=
  hc.mono 0 ‖a‖ 0 (fun n => by simp [norm_mul])

lemma Bnd.add {c d : ℕ → ℂ} {R : ENNReal} (hc : Bnd c R) (hd : Bnd d R) :
    Bnd (fun n => c n + d n) R := by
  refine Bnd.of_summable fun ρ hρ hρR => ?_
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((hc.summable 0 hρ.le hρR).add (hd.summable 0 hρ.le hρR))
  simp only [pow_zero, one_mul]
  rw [← add_mul]; gcongr; exact norm_add_le _ _

lemma Bnd.linear {c : ℕ → ℂ} {R : ENNReal} (hc : Bnd c R) (α : ℂ) :
    Bnd (fun n => (α + n) * c n) R := by
  refine hc.mono 1 ‖α‖ 1 (fun n => ?_)
  rw [norm_mul, pow_one]
  have : ‖α + (n : ℂ)‖ ≤ ‖α‖ + n := by
    refine (norm_add_le _ _).trans ?_; simp
  nlinarith [norm_nonneg (c n)]

/-- derivative coefficient sequence -/
def dS (c : ℕ → ℂ) : ℕ → ℂ := fun n => ((n : ℂ) + 1) * c (n + 1)

lemma Bnd.dSeq {c : ℕ → ℂ} {R : ENNReal} (hc : Bnd c R) : Bnd (FrobAux.dS c) R := by
  intro ρ hρ hρR
  have hs := hc.summable 1 hρ.le hρR
  refine ⟨(∑' n : ℕ, (n : ℝ) ^ 1 * ‖c n‖ * ρ ^ n) / ρ, fun n => ?_⟩
  rw [le_div_iff₀ hρ]
  have := hs.le_tsum (n + 1) (fun j _ => by positivity)
  refine le_trans (le_of_eq ?_) this
  simp only [FrobAux.dS, norm_mul, pow_one, pow_succ]
  push_cast
  rw [show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by
    rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]; push_cast; ring]
  ring

/-- sum function -/
noncomputable def S (c : ℕ → ℂ) (z : ℂ) : ℂ := ∑' n, c n * z ^ n

lemma Bnd.summable_norm {c : ℕ → ℂ} {R : ENNReal} (hc : Bnd c R) {z : ℂ}
    (hz : z ∈ Metric.eball (0 : ℂ) R) : Summable (fun n => ‖c n * z ^ n‖) := by
  have := hc.summable 0 (norm_nonneg z) (mem_eball_iff.mp hz)
  simpa [norm_mul, norm_pow] using this

lemma Bnd.hasSum {c : ℕ → ℂ} {R : ENNReal} (hc : Bnd c R) {z : ℂ}
    (hz : z ∈ Metric.eball (0 : ℂ) R) : HasSum (fun n => c n * z ^ n) (S c z) :=
  (hc.summable_norm hz).of_norm.hasSum

lemma S_zero (c : ℕ → ℂ) : S c 0 = c 0 := by
  rw [S, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

lemma Bnd.hasDerivAt {c : ℕ → ℂ} {R : ENNReal} (hc : Bnd c R) {z : ℂ}
    (hz : z ∈ Metric.eball (0 : ℂ) R) : HasDerivAt (S c) (S (FrobAux.dS c) z) z := by
  obtain ⟨ρ, hzρ, hρR⟩ := exists_rho hz
  have hρ : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hzρ
  have hu := (hc.summable 1 hρ.le hρR).div_const ρ
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun n w => c n * w ^ n)
    (g' := fun n w => c n * ((n : ℂ) * w ^ (n - 1))) hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) ρ).isPreconnected
    (fun n w _ => (hasDerivAt_pow n w).const_mul (c n))
    (fun n w hw => ?_) (y₀ := z) (mem_ball_zero_iff.mpr hzρ)
    (hc.summable_norm hz).of_norm (mem_ball_zero_iff.mpr hzρ)
  · have e : (∑' n, c n * ((n : ℂ) * z ^ (n - 1))) = S (FrobAux.dS c) z := by
      have hsum : Summable (fun n => c n * ((n : ℂ) * z ^ (n - 1))) := by
        rw [← summable_nat_add_iff 1]
        refine ((hc.dSeq).summable_norm hz).of_norm.congr (fun n => ?_)
        simp [FrobAux.dS]; ring
      rw [hsum.tsum_eq_zero_add, S]
      simp only [CharP.cast_eq_zero, zero_mul, mul_zero, zero_add, FrobAux.dS]
      congr 1; funext n; push_cast; ring_nf
    rw [← e]; exact key
  · rw [mem_ball_zero_iff] at hw
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, pow_one, le_div_iff₀ hρ]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]
      have : ‖w‖ ^ k ≤ ρ ^ k := pow_le_pow_left₀ (norm_nonneg _) hw.le k
      have h2 : 0 ≤ ‖c (k+1)‖ * ((k + 1 : ℕ) : ℝ) := by positivity
      calc ‖c (k + 1)‖ * (((k + 1 : ℕ) : ℝ) * ‖w‖ ^ k) * ρ
          ≤ ‖c (k + 1)‖ * (((k + 1 : ℕ) : ℝ) * ρ ^ k) * ρ := by gcongr
        _ = _ := by ring

lemma Bnd.differentiableOn {c : ℕ → ℂ} {R : ENNReal} (hc : Bnd c R) :
    DifferentiableOn ℂ (S c) (Metric.eball (0 : ℂ) R) :=
  fun _ hz => (hc.hasDerivAt hz).differentiableAt.differentiableWithinAt

/-- Cauchy product of power series -/
lemma hasSum_mul {c d : ℕ → ℂ} {z A B : ℂ} (hc : Summable (fun n => ‖c n * z ^ n‖))
    (hd : Summable (fun n => ‖d n * z ^ n‖)) (hA : HasSum (fun n => c n * z ^ n) A)
    (hB : HasSum (fun n => d n * z ^ n) B) :
    HasSum (fun n => (∑ k ∈ Finset.range (n + 1), c k * d (n - k)) * z ^ n) (A * B) := by
  have h1 := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hc hd
  have h2 := (summable_norm_sum_mul_range_of_summable_norm hc hd).of_norm
  rw [hA.tsum_eq, hB.tsum_eq] at h1
  have e : (fun n => (∑ k ∈ Finset.range (n + 1), c k * d (n - k)) * z ^ n) =
      (fun n => ∑ k ∈ Finset.range (n + 1), c k * z ^ k * (d (n - k) * z ^ (n - k))) := by
    funext n
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have : z ^ n = z ^ k * z ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hk']
    rw [this]; ring
  rw [e, h1]
  exact h2.hasSum

/-- shifting -/
lemma hasSum_shift {f : ℕ → ℂ} {z A : ℂ} (k : ℕ) (h : HasSum (fun n => f (n + k) * z ^ n) A)
    (h0 : ∀ i < k, f i = 0) : HasSum (fun n => f n * z ^ n) (z ^ k * A) := by
  rw [← hasSum_nat_add_iff' k]
  have : ∑ i ∈ Finset.range k, f i * z ^ i = 0 :=
    Finset.sum_eq_zero (fun i hi => by rw [h0 i (Finset.mem_range.mp hi), zero_mul])
  rw [this, sub_zero]
  have e : (fun n => f (n + k) * z ^ (n + k)) = fun n => z ^ k * (f (n + k) * z ^ n) := by
    funext n; rw [pow_add]; ring
  rw [e]; exact h.mul_left _

lemma geom_reflect_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, t ^ (n - k) ≤ 1 / (1 - t) := by
  have h1 : ∑ k ∈ Finset.range n, t ^ (n - k) = ∑ j ∈ Finset.range n, t ^ (j + 1) := by
    rw [← Finset.sum_range_reflect (fun j => t ^ (j + 1)) n]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have := Finset.mem_range.mp hk
    congr 1; omega
  rw [h1]
  have h2 : ∑ j ∈ Finset.range n, t ^ j ≤ 1 / (1 - t) := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) ht0 ht1
    rwa [← Finset.range_eq_Ico, pow_zero] at this
  calc ∑ j ∈ Finset.range n, t ^ (j + 1) = t * ∑ j ∈ Finset.range n, t ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
    _ ≤ 1 * ∑ j ∈ Finset.range n, t ^ j :=
        mul_le_mul_of_nonneg_right ht1.le (Finset.sum_nonneg (fun j _ => pow_nonneg ht0 j))
    _ ≤ 1 / (1 - t) := by rw [one_mul]; exact h2

/-- Convergence of the Frobenius recursion. -/
lemma conv {a p q e : ℕ → ℂ} {R : ENNReal} (hp : Bnd p R) (hq : Bnd q R) (he : Bnd e R)
    (α : ℂ) (F : ℕ → ℂ) (N : ℕ) (hF : ∀ n, N ≤ n → (n : ℝ) ^ 2 / 2 ≤ ‖F n‖)
    (hrec : ∀ n, N ≤ n →
      F n * a n + ∑ k ∈ Finset.range n, ((α + k) * p (n - k) + q (n - k)) * a k + e n = 0) :
    Bnd a R := by
  intro ρ hρ hρR
  obtain ⟨r, hρr, hrR⟩ := exists_between_real hρR
  have hr : 0 < r := hρ.trans hρr
  obtain ⟨Cp, hCp⟩ := hp r hr hrR
  obtain ⟨Cq, hCq⟩ := hq r hr hrR
  obtain ⟨Ce, hCe⟩ := he r hr hrR
  set M : ℝ := |Cp| + |Cq| + |Ce| with hM
  have hM0 : 0 ≤ M := by positivity
  set t : ℝ := ρ / r with ht
  have ht0 : 0 ≤ t := div_nonneg hρ.le hr.le
  have ht1 : t < 1 := (div_lt_one hr).mpr hρr
  have key : ∀ (c : ℕ → ℂ) (C : ℝ), (∀ n, ‖c n‖ * r ^ n ≤ C) → ∀ j, ‖c j‖ * ρ ^ j ≤ |C| * t ^ j := by
    intro c C hC j
    have : ‖c j‖ * ρ ^ j = (‖c j‖ * r ^ j) * t ^ j := by rw [ht, div_pow]; field_simp
    rw [this]; gcongr; exact (hC j).trans (le_abs_self C)
  have hpM : ∀ j, ‖p j‖ * ρ ^ j ≤ M * t ^ j := fun j =>
    (key p Cp hCp j).trans (by gcongr; rw [hM]; linarith [abs_nonneg Cq, abs_nonneg Ce])
  have hqM : ∀ j, ‖q j‖ * ρ ^ j ≤ M * t ^ j := fun j =>
    (key q Cq hCq j).trans (by gcongr; rw [hM]; linarith [abs_nonneg Cp, abs_nonneg Ce])
  have heM : ∀ j, ‖e j‖ * ρ ^ j ≤ M := fun j =>
    (key e Ce hCe j).trans (by
      calc |Ce| * t ^ j ≤ |Ce| * 1 := by gcongr; exact pow_le_one₀ ht0 ht1.le
        _ ≤ M := by rw [hM]; linarith [abs_nonneg Cp, abs_nonneg Cq])
  set s : ℝ := 1 / (1 - t) with hs
  have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg zero_le_one (by linarith)
  set D : ℝ := M * s
  have hD0 : 0 ≤ D := mul_nonneg hM0 hs0
  set N' : ℕ := N + ⌈‖α‖⌉₊ + ⌈8 * D⌉₊ + ⌈4 * M⌉₊ + 1 with hN'
  set K : ℝ := 1 + ∑ k ∈ Finset.range N', ‖a k‖ * ρ ^ k with hK
  have hK1 : 1 ≤ K := by
    rw [hK]; linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.range N') =>
      mul_nonneg (norm_nonneg (a k)) (pow_nonneg hρ.le k))]
  refine ⟨K, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases hn : n < N'
  · rw [hK]
    have := Finset.single_le_sum (f := fun k => ‖a k‖ * ρ ^ k)
      (fun k _ => mul_nonneg (norm_nonneg (a k)) (pow_nonneg hρ.le k)) (Finset.mem_range.mpr hn)
    linarith
  rw [not_lt] at hn
  have hNn : N ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnα : ‖α‖ ≤ n := by
    have := Nat.le_ceil ‖α‖
    have : (⌈‖α‖⌉₊ : ℝ) ≤ n := by exact_mod_cast (show ⌈‖α‖⌉₊ ≤ n by omega)
    linarith
  have hnD : 8 * D ≤ n := by
    have := Nat.le_ceil (8 * D)
    have : (⌈8 * D⌉₊ : ℝ) ≤ n := by exact_mod_cast (show ⌈8 * D⌉₊ ≤ n by omega)
    linarith
  have hnM : 4 * M ≤ n := by
    have := Nat.le_ceil (4 * M)
    have : (⌈4 * M⌉₊ : ℝ) ≤ n := by exact_mod_cast (show ⌈4 * M⌉₊ ≤ n by omega)
    linarith
  -- main estimate
  have hrecn := hrec n hNn
  have hFa : F n * a n = -(∑ k ∈ Finset.range n, ((α + k) * p (n - k) + q (n - k)) * a k + e n) := by
    linear_combination hrecn
  have hsum : ‖∑ k ∈ Finset.range n, ((α + k) * p (n - k) + q (n - k)) * a k‖ * ρ ^ n ≤
      (‖α‖ + n) * D * K := by
    calc ‖∑ k ∈ Finset.range n, ((α + k) * p (n - k) + q (n - k)) * a k‖ * ρ ^ n
        ≤ (∑ k ∈ Finset.range n, ‖((α + k) * p (n - k) + q (n - k)) * a k‖) * ρ ^ n := by
          gcongr; exact norm_sum_le _ _
      _ = ∑ k ∈ Finset.range n, (‖(α + k) * p (n - k) + q (n - k)‖ * ρ ^ (n - k)) *
            (‖a k‖ * ρ ^ k) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hk := Finset.mem_range.mp hk
          rw [norm_mul, show ρ ^ n = ρ ^ (n - k) * ρ ^ k by rw [← pow_add]; congr 1; omega]
          ring
      _ ≤ ∑ k ∈ Finset.range n, ((‖α‖ + n) * M * t ^ (n - k)) * K := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hk := Finset.mem_range.mp hk
          have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
          refine mul_le_mul ?_ (ih k hk) (mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le _))
            (mul_nonneg (mul_nonneg (by positivity) hM0) (pow_nonneg ht0 _))
          · calc ‖(α + k) * p (n - k) + q (n - k)‖ * ρ ^ (n - k)
                ≤ (‖α‖ + k) * (‖p (n - k)‖ * ρ ^ (n - k)) + ‖q (n - k)‖ * ρ ^ (n - k) := by
                  have h1 : ‖(α + k) * p (n - k) + q (n - k)‖ ≤ (‖α‖ + k) * ‖p (n - k)‖ +
                      ‖q (n - k)‖ := by
                    refine (norm_add_le _ _).trans ?_
                    rw [norm_mul]; gcongr
                    refine (norm_add_le _ _).trans ?_; simp
                  calc _ ≤ ((‖α‖ + k) * ‖p (n - k)‖ + ‖q (n - k)‖) * ρ ^ (n - k) := by gcongr
                    _ = _ := by ring
              _ ≤ (‖α‖ + k) * (M * t ^ (n - k)) + M * t ^ (n - k) :=
                  add_le_add (mul_le_mul_of_nonneg_left (hpM _) (by positivity)) (hqM _)
              _ = (‖α‖ + k + 1) * M * t ^ (n - k) := by ring
              _ ≤ (‖α‖ + n) * M * t ^ (n - k) := by
                  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hM0)
                    (pow_nonneg ht0 _)
                  linarith
      _ = (‖α‖ + n) * M * K * ∑ k ∈ Finset.range n, t ^ (n - k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
      _ ≤ (‖α‖ + n) * M * K * s := by
          gcongr
          exact geom_reflect_le ht0 ht1 n
      _ = (‖α‖ + n) * D * K := by ring
  have hmain : ‖F n‖ * (‖a n‖ * ρ ^ n) ≤ (‖α‖ + n) * D * K + M := by
    calc ‖F n‖ * (‖a n‖ * ρ ^ n) = ‖F n * a n‖ * ρ ^ n := by rw [norm_mul]; ring
      _ ≤ (‖∑ k ∈ Finset.range n, ((α + k) * p (n - k) + q (n - k)) * a k‖ + ‖e n‖) * ρ ^ n := by
          rw [hFa, norm_neg]; gcongr; exact norm_add_le _ _
      _ = ‖∑ k ∈ Finset.range n, ((α + k) * p (n - k) + q (n - k)) * a k‖ * ρ ^ n +
            ‖e n‖ * ρ ^ n := by ring
      _ ≤ (‖α‖ + n) * D * K + M := add_le_add hsum (heM n)
  have hA0 : 0 ≤ ‖a n‖ * ρ ^ n := mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le _)
  have hFn := hF n hNn
  have hbound : (‖α‖ + n) * D * K + M ≤ (n : ℝ) ^ 2 / 2 * K := by
    have e1 : (‖α‖ + n) * D * K ≤ 2 * n * D * K := by
      have : (‖α‖ + n) ≤ 2 * n := by linarith
      have hDK : 0 ≤ D * K := mul_nonneg hD0 (by linarith)
      nlinarith
    have e2 : 2 * n * D * K ≤ (n : ℝ) ^ 2 / 4 * K := by
      have : 2 * (n : ℝ) * D ≤ (n : ℝ) ^ 2 / 4 := by nlinarith
      nlinarith
    have e3 : M ≤ (n : ℝ) ^ 2 / 4 * K := by
      have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    linarith
  have hpos : 0 < (n : ℝ) ^ 2 / 2 := by positivity
  by_contra hcon
  rw [not_le] at hcon
  have : (n : ℝ) ^ 2 / 2 * K < (n : ℝ) ^ 2 / 2 * (‖a n‖ * ρ ^ n) :=
    mul_lt_mul_of_pos_left hcon hpos
  have : (n : ℝ) ^ 2 / 2 * (‖a n‖ * ρ ^ n) ≤ ‖F n‖ * (‖a n‖ * ρ ^ n) :=
    mul_le_mul_of_nonneg_right hFn hA0
  linarith

end FrobAux

-- ===== Ser =====
open Complex Filter Topology

namespace FrobAux

noncomputable def tc (f : ℂ → ℂ) (n : ℕ) : ℂ := ((n.factorial : ℂ))⁻¹ * iteratedDeriv n f 0

lemma tc_hasSum {f : ℂ → ℂ} {R : ENNReal} (hf : DifferentiableOn ℂ f (Metric.eball (0 : ℂ) R))
    {z : ℂ} (hz : z ∈ Metric.eball (0 : ℂ) R) : HasSum (fun n => tc f n * z ^ n) (f z) := by
  have := Complex.hasSum_taylorSeries_on_eball hf hz
  simp only [sub_zero, smul_eq_mul] at this
  refine this.congr_fun (fun n => ?_)
  simp only [tc]; ring

lemma tc_zero (f : ℂ → ℂ) : tc f 0 = f 0 := by simp [tc]

lemma tc_bnd {f : ℂ → ℂ} {R : ENNReal} (hf : DifferentiableOn ℂ f (Metric.eball (0 : ℂ) R)) :
    Bnd (tc f) R := by
  intro ρ hρ hρR
  have hz : (ρ : ℂ) ∈ Metric.eball (0 : ℂ) R := by
    rw [mem_eball_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]; exact hρR
  have h := (tc_hasSum hf hz).summable.tendsto_atTop_zero.norm
  obtain ⟨C, hC⟩ := h.bddAbove_range
  refine ⟨C, fun n => ?_⟩
  have := hC ⟨n, rfl⟩
  simpa [norm_mul, norm_pow, abs_of_pos hρ] using this

noncomputable def Fn (α p0 q0 : ℂ) (n : ℕ) : ℂ := (α + n) * (α + n - 1) + p0 * (α + n) + q0

/-- the operator identity: coefficients of
`z² h'' + (2α + P) z h' + (α(α-1) + αP + Q) h`. -/
lemma L_hasSum {c p q : ℕ → ℂ} {R : ENNReal} (hc : Bnd c R) (hp : Bnd p R) (hq : Bnd q R)
    (α : ℂ) {z : ℂ} (hz : z ∈ Metric.eball (0 : ℂ) R) :
    HasSum (fun n => (Fn α (p 0) (q 0) n * c n +
        ∑ k ∈ Finset.range n, ((α + k) * p (n - k) + q (n - k)) * c k) * z ^ n)
      (z ^ 2 * S (dS (dS c)) z + (2 * α + S p z) * z * S (dS c) z +
        (α * (α - 1) + α * S p z + S q z) * S c z) := by
  have h0 := hc.hasSum hz
  have h1 : HasSum (fun n : ℕ => ((n : ℂ) * c n) * z ^ n) (z ^ 1 * S (dS c) z) := by
    refine hasSum_shift (f := fun n : ℕ => (n : ℂ) * c n) 1 ?_ (fun i hi => by
      obtain rfl : i = 0 := by omega
      simp)
    refine ((hc.dSeq).hasSum hz).congr_fun (fun n => ?_)
    simp [dS]
  have h2 : HasSum (fun n : ℕ => ((n : ℂ) * ((n : ℂ) - 1) * c n) * z ^ n)
      (z ^ 2 * S (dS (dS c)) z) := by
    refine hasSum_shift (f := fun n : ℕ => (n : ℂ) * ((n : ℂ) - 1) * c n) 2 ?_ (fun i hi => by
      interval_cases i <;> simp)
    refine ((hc.dSeq.dSeq).hasSum hz).congr_fun (fun n => ?_)
    simp only [dS]; push_cast; ring
  have hB : HasSum (fun n => ((α + n) * c n) * z ^ n) (z * S (dS c) z + α * S c z) := by
    rw [pow_one] at h1
    refine (h1.add (h0.mul_left α)).congr_fun (fun n => ?_)
    ring
  have hP := hasSum_mul ((hc.linear α).summable_norm hz) (hp.summable_norm hz) hB (hp.hasSum hz)
  have hQ := hasSum_mul (hc.summable_norm hz) (hq.summable_norm hz) h0 (hq.hasSum hz)
  have hA : HasSum (fun n => ((α + n) * (α + n - 1) * c n) * z ^ n)
      (z ^ 2 * S (dS (dS c)) z + (2 * α * (z ^ 1 * S (dS c) z) + α * (α - 1) * S c z)) := by
    refine (h2.add ((h1.mul_left (2 * α)).add (h0.mul_left (α * (α - 1))))).congr_fun
      (fun n => ?_)
    ring
  have htot := hA.add (hP.add hQ)
  convert htot using 1
  · funext n
    simp only [Fn]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self]
    have : ∑ k ∈ Finset.range n, ((α + k) * p (n - k) + q (n - k)) * c k =
        ∑ k ∈ Finset.range n, (α + k) * c k * p (n - k) +
          ∑ k ∈ Finset.range n, c k * q (n - k) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [this]; ring
  · simp only [S]; ring

/-- the recursive coefficients -/
noncomputable def rc (α : ℂ) (p q e : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => -(∑ k : Fin (n + 1), ((α + ((k : ℕ) : ℂ)) * p (n + 1 - k) + q (n + 1 - k)) *
      rc α p q e k + e (n + 1)) / Fn α (p 0) (q 0) (n + 1)

lemma rc_zero (α : ℂ) (p q e : ℕ → ℂ) : rc α p q e 0 = 1 := by rw [rc]

lemma rc_succ (α : ℂ) (p q e : ℕ → ℂ) (n : ℕ) : rc α p q e (n + 1) =
    -(∑ k ∈ Finset.range (n + 1), ((α + k) * p (n + 1 - k) + q (n + 1 - k)) * rc α p q e k
      + e (n + 1)) / Fn α (p 0) (q 0) (n + 1) := by
  rw [rc, Fin.sum_univ_eq_sum_range (fun k => ((α + (k : ℂ)) * p (n + 1 - k) + q (n + 1 - k)) *
      rc α p q e k)]

lemma rc_rec (α : ℂ) (p q e : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n) (hF : Fn α (p 0) (q 0) n ≠ 0) :
    Fn α (p 0) (q 0) n * rc α p q e n +
      ∑ k ∈ Finset.range n, ((α + k) * p (n - k) + q (n - k)) * rc α p q e k + e n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [rc_succ]
  field_simp
  ring

lemma rc_eq_zero (α : ℂ) (p q e : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n) (hF : Fn α (p 0) (q 0) n = 0) :
    rc α p q e n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [rc_succ, hF, div_zero]

lemma rc_congr (α : ℂ) (p q e e' : ℕ → ℂ) (m : ℕ) (h : ∀ n < m, e n = e' n) :
    ∀ n < m, rc α p q e n = rc α p q e' n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases n with _ | n
    · rw [rc_zero, rc_zero]
    · rw [rc_succ, rc_succ, h (n + 1) hn]
      congr 3
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [ih k (Finset.mem_range.mp hk) (by have := Finset.mem_range.mp hk; omega)]

lemma norm_lower (d : ℂ) (n : ℕ) (hn : 2 * ‖d‖ ≤ n) :
    (n : ℝ) ^ 2 / 2 ≤ ‖(n : ℂ) * ((n : ℂ) + d)‖ := by
  rw [norm_mul, Complex.norm_natCast]
  have h1 : (n : ℝ) - ‖d‖ ≤ ‖(n : ℂ) + d‖ := by
    have := norm_sub_le ((n : ℂ) + d) d
    rw [add_sub_cancel_right, Complex.norm_natCast] at this
    linarith
  have : (n : ℝ) / 2 ≤ ‖(n : ℂ) + d‖ := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- generic Frobenius series solution, L-form. -/
theorem frob_L {P Q : ℂ → ℂ} {R : ENNReal}
    (hP : DifferentiableOn ℂ P (Metric.eball (0 : ℂ) R))
    (hQ : DifferentiableOn ℂ Q (Metric.eball (0 : ℂ) R))
    (α d : ℂ) (e : ℕ → ℂ) (he : Bnd e R)
    (hFn : ∀ n : ℕ, Fn α (P 0) (Q 0) n = n * (n + d)) (he0 : e 0 = 0)
    (hres : ∀ n : ℕ, 1 ≤ n → (n : ℂ) + d = 0 →
      ∑ k ∈ Finset.range n, ((α + k) * tc P (n - k) + tc Q (n - k)) *
        rc α (tc P) (tc Q) e k + e n = 0) :
    Bnd (rc α (tc P) (tc Q) e) R ∧
    ∀ z ∈ Metric.eball (0 : ℂ) R,
      z ^ 2 * S (dS (dS (rc α (tc P) (tc Q) e))) z +
        (2 * α + P z) * z * S (dS (rc α (tc P) (tc Q) e)) z +
        (α * (α - 1) + α * P z + Q z) * S (rc α (tc P) (tc Q) e) z + S e z = 0 := by
  set c := rc α (tc P) (tc Q) e with hc
  have hFn' : ∀ n, Fn α (tc P 0) (tc Q 0) n = n * (n + d) := by
    intro n; rw [tc_zero, tc_zero]; exact hFn n
  have hE : ∀ n, Fn α (tc P 0) (tc Q 0) n * c n +
      ∑ k ∈ Finset.range n, ((α + k) * tc P (n - k) + tc Q (n - k)) * c k + e n = 0 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hFn', he0]
    by_cases hF : Fn α (tc P 0) (tc Q 0) n = 0
    · rw [hc, rc_eq_zero α _ _ e n hn hF, mul_zero, zero_add]
      refine hres n hn ?_
      rw [hFn'] at hF
      rcases mul_eq_zero.mp hF with h | h
      · exact absurd h (by exact_mod_cast hn.ne')
      · exact h
    · exact rc_rec α _ _ e n hn hF
  have hbnd : Bnd c R := by
    refine conv (tc_bnd hP) (tc_bnd hQ) he α (Fn α (tc P 0) (tc Q 0)) ⌈2 * ‖d‖⌉₊
      (fun n hn => ?_) (fun n _ => hE n)
    rw [hFn']
    exact norm_lower d n ((Nat.le_ceil _).trans (by exact_mod_cast hn))
  refine ⟨hbnd, fun z hz => ?_⟩
  have hL := L_hasSum hbnd (tc_bnd hP) (tc_bnd hQ) α hz
  have hS := hL.add (he.hasSum hz)
  have hzero : HasSum (fun n => (Fn α (tc P 0) (tc Q 0) n * c n +
      ∑ k ∈ Finset.range n, ((α + k) * tc P (n - k) + tc Q (n - k)) * c k) * z ^ n +
      e n * z ^ n) 0 := by
    have : (fun n => (Fn α (tc P 0) (tc Q 0) n * c n +
      ∑ k ∈ Finset.range n, ((α + k) * tc P (n - k) + tc Q (n - k)) * c k) * z ^ n +
      e n * z ^ n) = fun _ => 0 := by
      funext n; rw [← add_mul, hE n, zero_mul]
    rw [this]; exact hasSum_zero
  have := hS.unique hzero
  have hPz : S (tc P) z = P z := (tc_hasSum hP hz).unique ((tc_bnd hP).hasSum hz) |>.symm
  have hQz : S (tc Q) z = Q z := (tc_hasSum hQ hz).unique ((tc_bnd hQ).hasSum hz) |>.symm
  rw [hPz, hQz] at this
  exact this

end FrobAux

-- ===== Calc =====
open Complex Filter Topology

namespace FrobAux

lemma deriv2_of {U : Set ℂ} (hU : IsOpen U) {u u' u'' : ℂ → ℂ}
    (h1 : ∀ z ∈ U, HasDerivAt u (u' z) z) (h2 : ∀ z ∈ U, HasDerivAt u' (u'' z) z) :
    ∀ z ∈ U, DifferentiableAt ℂ u z ∧ DifferentiableAt ℂ (deriv u) z ∧
      deriv u z = u' z ∧ deriv (deriv u) z = u'' z := by
  intro z hz
  have hev : deriv u =ᶠ[𝓝 z] u' := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact (h1 w hw).deriv
  have hd : HasDerivAt (deriv u) (u'' z) z := (h2 z hz).congr_of_eventuallyEq hev
  exact ⟨(h1 z hz).differentiableAt, hd.differentiableAt, (h1 z hz).deriv, hd.deriv⟩

lemma cpow_sub_one' {z : ℂ} (hz : z ≠ 0) (α : ℂ) : z ^ (α - 1) = z ^ α * z⁻¹ := by
  rw [cpow_sub _ _ hz, cpow_one, div_eq_mul_inv]

/-- first derivative of `z^α h` -/
noncomputable def u1 (α : ℂ) (h h1 : ℂ → ℂ) (w : ℂ) : ℂ := w ^ α * (α * w⁻¹ * h w + h1 w)
/-- second derivative of `z^α h` -/
noncomputable def u2 (α : ℂ) (h h1 h2 : ℂ → ℂ) (w : ℂ) : ℂ :=
  w ^ α * (α * (α - 1) * w⁻¹ ^ 2 * h w + 2 * α * w⁻¹ * h1 w + h2 w)

lemma hasDerivAt_u0 (α : ℂ) {h h1 : ℂ → ℂ} {z : ℂ} (hz : z ∈ slitPlane)
    (hh : HasDerivAt h (h1 z) z) : HasDerivAt (fun w => w ^ α * h w) (u1 α h h1 z) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have := ((hasStrictDerivAt_cpow_const (c := α) hz).hasDerivAt).mul hh
  refine this.congr_deriv ?_
  rw [u1, cpow_sub_one' hz0]; ring

lemma hasDerivAt_u1 (α : ℂ) {h h1 h2 : ℂ → ℂ} {z : ℂ} (hz : z ∈ slitPlane)
    (hh : HasDerivAt h (h1 z) z) (hh1 : HasDerivAt h1 (h2 z) z) :
    HasDerivAt (u1 α h h1) (u2 α h h1 h2 z) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hc := (hasStrictDerivAt_cpow_const (c := α) hz).hasDerivAt
  have hi := hasDerivAt_inv hz0
  have := hc.mul ((((hi.const_mul α)).mul hh).add hh1)
  refine (this.congr_deriv ?_)
  rw [u2, cpow_sub_one' hz0]
  simp only [Pi.mul_apply, Pi.add_apply]
  field_simp
  ring

/-- the log solution `log w * (w^α h w)` -/
noncomputable def v1 (α : ℂ) (h h1 : ℂ → ℂ) (w : ℂ) : ℂ :=
  w⁻¹ * (w ^ α * h w) + log w * u1 α h h1 w
noncomputable def v2 (α : ℂ) (h h1 h2 : ℂ → ℂ) (w : ℂ) : ℂ :=
  -(w⁻¹ ^ 2) * (w ^ α * h w) + 2 * w⁻¹ * u1 α h h1 w + log w * u2 α h h1 h2 w

lemma hasDerivAt_v0 (α : ℂ) {h h1 : ℂ → ℂ} {z : ℂ} (hz : z ∈ slitPlane)
    (hh : HasDerivAt h (h1 z) z) :
    HasDerivAt (fun w => log w * (w ^ α * h w)) (v1 α h h1 z) z := by
  have := (hasDerivAt_log hz).mul (hasDerivAt_u0 α hz hh)
  refine this.congr_deriv ?_
  rw [v1]

lemma hasDerivAt_v1 (α : ℂ) {h h1 h2 : ℂ → ℂ} {z : ℂ} (hz : z ∈ slitPlane)
    (hh : HasDerivAt h (h1 z) z) (hh1 : HasDerivAt h1 (h2 z) z) :
    HasDerivAt (v1 α h h1) (v2 α h h1 h2 z) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have := ((hasDerivAt_inv hz0).mul (hasDerivAt_u0 α hz hh)).add
    ((hasDerivAt_log hz).mul (hasDerivAt_u1 α hz hh hh1))
  refine this.congr_deriv ?_
  rw [v2]
  field_simp
  ring

end FrobAux

-- ===== Sol =====
open Complex Filter Topology TeschlODE.Frobenius

namespace FrobAux

lemma isOpen_slitDisc (R : ENNReal) : IsOpen (slitDisc R) :=
  Metric.isOpen_eball.inter isOpen_slitPlane

lemma p_eq {p P : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) (h : z * p z = P z) : p z = P z * z⁻¹ := by
  rw [← h]; field_simp

lemma q_eq {q Q : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) (h : z ^ 2 * q z = Q z) : q z = Q z * z⁻¹ ^ 2 := by
  rw [← h]; field_simp

theorem isSol_pow (p q P Q : ℂ → ℂ) (R : ENNReal)
    (hpP : ∀ z ∈ Metric.eball (0 : ℂ) R, z ≠ 0 → z * p z = P z)
    (hqQ : ∀ z ∈ Metric.eball (0 : ℂ) R, z ≠ 0 → z ^ 2 * q z = Q z)
    (α : ℂ) (h h1 h2 : ℂ → ℂ)
    (hh : ∀ z ∈ Metric.eball (0 : ℂ) R, HasDerivAt h (h1 z) z)
    (hh1 : ∀ z ∈ Metric.eball (0 : ℂ) R, HasDerivAt h1 (h2 z) z)
    (hL : ∀ z ∈ Metric.eball (0 : ℂ) R,
      z ^ 2 * h2 z + (2 * α + P z) * z * h1 z + (α * (α - 1) + α * P z + Q z) * h z = 0) :
    IsSolution p q (slitDisc R) (fun z => z ^ α * h z) := by
  have hD := deriv2_of (isOpen_slitDisc R) (u := fun z => z ^ α * h z) (u' := u1 α h h1)
    (u'' := u2 α h h1 h2) (fun z hz => hasDerivAt_u0 α hz.2 (hh z hz.1))
    (fun z hz => hasDerivAt_u1 α hz.2 (hh z hz.1) (hh1 z hz.1))
  intro z hz
  obtain ⟨d1, d2, e1, e2⟩ := hD z hz
  refine ⟨d1, d2, ?_⟩
  rw [e1, e2]
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz.2
  rw [p_eq hz0 (hpP z hz.1 hz0), q_eq hz0 (hqQ z hz.1 hz0)]
  have hL' : h2 z + (2 * α + P z) * z⁻¹ * h1 z + (α * (α - 1) + α * P z + Q z) * z⁻¹ ^ 2 * h z
      = 0 := by
    have : h2 z + (2 * α + P z) * z⁻¹ * h1 z + (α * (α - 1) + α * P z + Q z) * z⁻¹ ^ 2 * h z =
        z⁻¹ ^ 2 * (z ^ 2 * h2 z + (2 * α + P z) * z * h1 z +
          (α * (α - 1) + α * P z + Q z) * h z) := by field_simp
    rw [this, hL z hz.1, mul_zero]
  simp only [u1, u2]
  linear_combination (z ^ α) * hL'

theorem isSol_log (p q P Q : ℂ → ℂ) (R : ENNReal)
    (hpP : ∀ z ∈ Metric.eball (0 : ℂ) R, z ≠ 0 → z * p z = P z)
    (hqQ : ∀ z ∈ Metric.eball (0 : ℂ) R, z ≠ 0 → z ^ 2 * q z = Q z)
    (α₁ α₂ c : ℂ) (m : ℕ) (hm : α₁ = α₂ + m) (h h1 h2 k k1 k2 : ℂ → ℂ)
    (hh : ∀ z ∈ Metric.eball (0 : ℂ) R, HasDerivAt h (h1 z) z)
    (hh1 : ∀ z ∈ Metric.eball (0 : ℂ) R, HasDerivAt h1 (h2 z) z)
    (hk : ∀ z ∈ Metric.eball (0 : ℂ) R, HasDerivAt k (k1 z) z)
    (hk1 : ∀ z ∈ Metric.eball (0 : ℂ) R, HasDerivAt k1 (k2 z) z)
    (hL1 : ∀ z ∈ Metric.eball (0 : ℂ) R,
      z ^ 2 * h2 z + (2 * α₁ + P z) * z * h1 z + (α₁ * (α₁ - 1) + α₁ * P z + Q z) * h z = 0)
    (hL2 : ∀ z ∈ Metric.eball (0 : ℂ) R,
      z ^ 2 * k2 z + (2 * α₂ + P z) * z * k1 z + (α₂ * (α₂ - 1) + α₂ * P z + Q z) * k z +
        c * z ^ m * (2 * z * h1 z + (2 * α₁ + P z - 1) * h z) = 0) :
    IsSolution p q (slitDisc R)
      (fun z => z ^ α₂ * k z + c * Complex.log z * (z ^ α₁ * h z)) := by
  have hfun : (fun z => z ^ α₂ * k z + c * Complex.log z * (z ^ α₁ * h z)) =
      (fun z => z ^ α₂ * k z + c * (Complex.log z * (z ^ α₁ * h z))) := by
    funext z; ring
  rw [hfun]
  have hD := deriv2_of (isOpen_slitDisc R)
    (u := fun z => z ^ α₂ * k z + c * (Complex.log z * (z ^ α₁ * h z)))
    (u' := fun z => u1 α₂ k k1 z + c * v1 α₁ h h1 z)
    (u'' := fun z => u2 α₂ k k1 k2 z + c * v2 α₁ h h1 h2 z)
    (fun z hz => (hasDerivAt_u0 α₂ hz.2 (hk z hz.1)).add
      ((hasDerivAt_v0 α₁ hz.2 (hh z hz.1)).const_mul c))
    (fun z hz => (hasDerivAt_u1 α₂ hz.2 (hk z hz.1) (hk1 z hz.1)).add
      ((hasDerivAt_v1 α₁ hz.2 (hh z hz.1) (hh1 z hz.1)).const_mul c))
  intro z hz
  obtain ⟨d1, d2, e1, e2⟩ := hD z hz
  refine ⟨d1, d2, ?_⟩
  rw [e1, e2]
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz.2
  rw [p_eq hz0 (hpP z hz.1 hz0), q_eq hz0 (hqQ z hz.1 hz0)]
  have hL1' : h2 z + (2 * α₁ + P z) * z⁻¹ * h1 z +
      (α₁ * (α₁ - 1) + α₁ * P z + Q z) * z⁻¹ ^ 2 * h z = 0 := by
    have : h2 z + (2 * α₁ + P z) * z⁻¹ * h1 z +
        (α₁ * (α₁ - 1) + α₁ * P z + Q z) * z⁻¹ ^ 2 * h z =
        z⁻¹ ^ 2 * (z ^ 2 * h2 z + (2 * α₁ + P z) * z * h1 z +
          (α₁ * (α₁ - 1) + α₁ * P z + Q z) * h z) := by field_simp
    rw [this, hL1 z hz.1, mul_zero]
  have hL2' : k2 z + (2 * α₂ + P z) * z⁻¹ * k1 z +
      (α₂ * (α₂ - 1) + α₂ * P z + Q z) * z⁻¹ ^ 2 * k z +
      c * z ^ m * (2 * z⁻¹ * h1 z + (2 * α₁ + P z - 1) * z⁻¹ ^ 2 * h z) = 0 := by
    have : k2 z + (2 * α₂ + P z) * z⁻¹ * k1 z +
      (α₂ * (α₂ - 1) + α₂ * P z + Q z) * z⁻¹ ^ 2 * k z +
      c * z ^ m * (2 * z⁻¹ * h1 z + (2 * α₁ + P z - 1) * z⁻¹ ^ 2 * h z) =
        z⁻¹ ^ 2 * (z ^ 2 * k2 z + (2 * α₂ + P z) * z * k1 z +
          (α₂ * (α₂ - 1) + α₂ * P z + Q z) * k z +
          c * z ^ m * (2 * z * h1 z + (2 * α₁ + P z - 1) * h z)) := by field_simp
    rw [this, hL2 z hz.1, mul_zero]
  have hB : z ^ α₁ = z ^ α₂ * z ^ m := by
    rw [hm, cpow_add _ _ hz0, cpow_natCast]
  simp only [u1, u2, v1, v2]
  linear_combination (z ^ α₂) * hL2' + c * Complex.log z * z ^ α₁ * hL1' +
    c * (2 * z⁻¹ * h1 z + (2 * α₁ + P z - 1) * z⁻¹ ^ 2 * h z) * hB

end FrobAux

-- ===== Indep =====
open Complex Filter Topology TeschlODE.Frobenius

namespace FrobAux

lemma seq_tendsto {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k : ℕ => ((ε / ((k : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => ε / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    have := tendsto_const_div_atTop_nhds_zero_nat ε
    have h2 := this.comp (tendsto_add_atTop_nat 2)
    refine h2.congr (fun k => ?_)
    simp
  have := (continuous_ofReal.tendsto 0).comp h
  rw [ofReal_zero] at this
  exact this

lemma seq_pos {ε : ℝ} (hε : 0 < ε) (k : ℕ) : 0 < ε / ((k : ℝ) + 2) := by positivity

lemma seq_lt {ε : ℝ} (hε : 0 < ε) (k : ℕ) : ε / ((k : ℝ) + 2) < ε := by
  rw [div_lt_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]

lemma zero_of_cont {φ : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε) (hφ : ContinuousAt φ 0)
    (h : ∀ x : ℝ, 0 < x → x < ε → φ x = 0) : φ 0 = 0 := by
  have h1 := hφ.tendsto.comp (seq_tendsto hε)
  have h2 : (φ ∘ fun k : ℕ => ((ε / ((k : ℝ) + 2) : ℝ) : ℂ)) = fun _ => 0 := by
    funext k; exact h _ (seq_pos hε k) (seq_lt hε k)
  rw [h2] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

/-- a small disc around `0` inside `eball 0 R` where given functions do not vanish. -/
lemma exists_eps {R : ENNReal} (hR : 0 < R) {h₁ h₂ : ℂ → ℂ}
    (hh₁ : DifferentiableOn ℂ h₁ (Metric.eball (0 : ℂ) R))
    (hh₂ : DifferentiableOn ℂ h₂ (Metric.eball (0 : ℂ) R)) (h₁0 : h₁ 0 = 1) (h₂0 : h₂ 0 = 1) :
    ∃ ε > 0, Metric.ball (0 : ℂ) ε ⊆ Metric.eball (0 : ℂ) R ∧
      ∀ z ∈ Metric.ball (0 : ℂ) ε, h₁ z ≠ 0 ∧ h₂ z ≠ 0 := by
  have hn : Metric.eball (0 : ℂ) R ∈ 𝓝 (0 : ℂ) := Metric.eball_mem_nhds 0 hR
  have c1 : ContinuousAt h₁ 0 := (hh₁.differentiableAt hn).continuousAt
  have c2 : ContinuousAt h₂ 0 := (hh₂.differentiableAt hn).continuousAt
  have e1 : ∀ᶠ z in 𝓝 (0 : ℂ), h₁ z ≠ 0 := c1.eventually_ne (by rw [h₁0]; exact one_ne_zero)
  have e2 : ∀ᶠ z in 𝓝 (0 : ℂ), h₂ z ≠ 0 := c2.eventually_ne (by rw [h₂0]; exact one_ne_zero)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hn (Filter.inter_mem e1 e2))
  exact ⟨ε, hε, fun z hz => (hsub hz).1, fun z hz => (hsub hz).2⟩

lemma real_mem {ε : ℝ} {x : ℝ} (hx : 0 < x) (hxε : x < ε) :
    (x : ℂ) ∈ Metric.ball (0 : ℂ) ε ∧ (x : ℂ) ∈ slitPlane := by
  refine ⟨?_, ofReal_mem_slitPlane.mpr hx⟩
  rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_of_pos hx]; exact hxε

/-- The derivative trick: if `z^s = g z` on the slit part of a disc where `g` is holomorphic, then
`s * g 0 = 0`. -/
lemma cpow_eq_holo {s : ℂ} {g : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) ε))
    (h : ∀ z ∈ Metric.ball (0 : ℂ) ε, z ∈ slitPlane → z ^ s = g z) : s * g 0 = 0 := by
  have hV : IsOpen (Metric.ball (0 : ℂ) ε ∩ slitPlane) := Metric.isOpen_ball.inter isOpen_slitPlane
  have hdg : DifferentiableOn ℂ (deriv g) (Metric.ball (0 : ℂ) ε) := hg.deriv Metric.isOpen_ball
  have hb : Metric.ball (0 : ℂ) ε ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hε
  have hφ : ContinuousAt (fun w => s * g w - w * deriv g w) 0 :=
    ((continuousAt_const.mul (hg.differentiableAt hb).continuousAt).sub
      (continuousAt_id.mul (hdg.differentiableAt hb).continuousAt))
  have := zero_of_cont hε hφ (fun x hx hxε => ?_)
  · simpa using this
  obtain ⟨hxb, hxs⟩ := real_mem hx hxε
  set z : ℂ := (x : ℂ)
  have hz0 : z ≠ 0 := slitPlane_ne_zero hxs
  have hev : (fun w => w ^ s) =ᶠ[𝓝 z] g := by
    filter_upwards [hV.mem_nhds ⟨hxb, hxs⟩] with w hw
    exact h w hw.1 hw.2
  have hd1 : deriv (fun w => w ^ s) z = s * z ^ (s - 1) :=
    (hasStrictDerivAt_cpow_const hxs).hasDerivAt.deriv
  have hd2 := hev.deriv_eq
  rw [hd1] at hd2
  have hgz : g z = z ^ s := (h z hxb hxs).symm
  show s * g z - z * deriv g z = 0
  rw [← hd2, hgz, cpow_sub _ _ hz0, cpow_one]
  field_simp
  ring

/-- same for `log`: if `log z = g z` on the slit part, contradiction. -/
lemma log_ne_holo {g : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) ε))
    (h : ∀ z ∈ Metric.ball (0 : ℂ) ε, z ∈ slitPlane → Complex.log z = g z) : False := by
  have hV : IsOpen (Metric.ball (0 : ℂ) ε ∩ slitPlane) := Metric.isOpen_ball.inter isOpen_slitPlane
  have hdg : DifferentiableOn ℂ (deriv g) (Metric.ball (0 : ℂ) ε) := hg.deriv Metric.isOpen_ball
  have hb : Metric.ball (0 : ℂ) ε ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hε
  have hφ : ContinuousAt (fun w => 1 - w * deriv g w) 0 :=
    (continuousAt_const.sub (continuousAt_id.mul (hdg.differentiableAt hb).continuousAt))
  have := zero_of_cont hε hφ (fun x hx hxε => ?_)
  · simp at this
  obtain ⟨hxb, hxs⟩ := real_mem hx hxε
  set z : ℂ := (x : ℂ)
  have hz0 : z ≠ 0 := slitPlane_ne_zero hxs
  have hev : Complex.log =ᶠ[𝓝 z] g := by
    filter_upwards [hV.mem_nhds ⟨hxb, hxs⟩] with w hw
    exact h w hw.1 hw.2
  have hd2 := hev.deriv_eq
  rw [(hasDerivAt_log hxs).deriv] at hd2
  show 1 - z * deriv g z = 0
  rw [← hd2]
  field_simp
  ring

end FrobAux

-- ===== Indep2 =====
open Complex Filter Topology TeschlODE.Frobenius

namespace FrobAux

lemma cpow_ne {z α : ℂ} (hz : z ≠ 0) : z ^ α ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hz)

theorem indep1 {R : ENNReal} (hR : 0 < R) (α₁ α₂ : ℂ) (hs : α₁ - α₂ ≠ 0) {h₁ h₂ : ℂ → ℂ}
    (hh₁ : DifferentiableOn ℂ h₁ (Metric.eball (0 : ℂ) R))
    (hh₂ : DifferentiableOn ℂ h₂ (Metric.eball (0 : ℂ) R)) (h₁0 : h₁ 0 = 1) (h₂0 : h₂ 0 = 1)
    (a b : ℂ) (H : ∀ z ∈ slitDisc R, a * (z ^ α₁ * h₁ z) + b * (z ^ α₂ * h₂ z) = 0) :
    a = 0 ∧ b = 0 := by
  obtain ⟨ε, hε, hsub, hne⟩ := exists_eps hR hh₁ hh₂ h₁0 h₂0
  have Hz : ∀ z ∈ Metric.ball (0 : ℂ) ε, z ∈ slitPlane →
      a * (z ^ α₁ * h₁ z) + b * (z ^ α₂ * h₂ z) = 0 := fun z hz hzs => H z ⟨hsub hz, hzs⟩
  have hx := real_mem (half_pos hε) (half_lt_self hε)
  set x : ℂ := ((ε / 2 : ℝ) : ℂ)
  have hx0 : x ≠ 0 := slitPlane_ne_zero hx.2
  have ha : a = 0 := by
    by_contra ha
    have hg : DifferentiableOn ℂ (fun w => -(b / a) * h₂ w / h₁ w) (Metric.ball (0 : ℂ) ε) :=
      ((differentiableOn_const _).mul (hh₂.mono hsub)).div (hh₁.mono hsub)
        (fun z hz => (hne z hz).1)
    have key := cpow_eq_holo (s := α₁ - α₂) hε hg (fun z hz hzs => by
      have hz0 : z ≠ 0 := slitPlane_ne_zero hzs
      have e : z ^ α₁ = z ^ α₂ * z ^ (α₁ - α₂) := by
        rw [← cpow_add _ _ hz0]; congr 1; ring
      have H1 := Hz z hz hzs
      rw [e] at H1
      have H2 : a * z ^ (α₁ - α₂) * h₁ z + b * h₂ z = 0 := by
        have := cpow_ne (α := α₂) hz0
        apply (mul_left_cancel₀ this)
        linear_combination H1
      have := (hne z hz).1
      field_simp
      linear_combination H2)
    simp only [h₁0, h₂0, div_one, mul_one] at key
    have hb : b = 0 := by
      rcases mul_eq_zero.mp key with h | h
      · exact absurd h hs
      · field_simp at h; simpa using h
    have := Hz x hx.1 hx.2
    rw [hb, zero_mul, add_zero] at this
    rcases mul_eq_zero.mp this with h | h
    · exact ha h
    · rcases mul_eq_zero.mp h with h | h
      · exact cpow_ne hx0 h
      · exact (hne x hx.1).1 h
  refine ⟨ha, ?_⟩
  have := Hz x hx.1 hx.2
  rw [ha, zero_mul, zero_add] at this
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h (cpow_ne hx0)
    · exact absurd h (hne x hx.1).2

lemma log_pow_tendsto {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun k : ℕ => Complex.log ((ε / ((k : ℝ) + 2) : ℝ) : ℂ) *
      (((ε / ((k : ℝ) + 2) : ℝ) : ℂ)) ^ m) atTop (𝓝 0) := by
  have hr : Tendsto (fun k : ℕ => ε / ((k : ℝ) + 2)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall (fun k => seq_pos hε k)⟩
    have := tendsto_const_div_atTop_nhds_zero_nat ε
    have h2 := this.comp (tendsto_add_atTop_nat 2)
    refine h2.congr (fun k => ?_)
    simp
  have h := (_root_.tendsto_log_mul_rpow_nhdsGT_zero (r := (m : ℝ))
    (by exact_mod_cast hm)).comp hr
  have h' := (continuous_ofReal.tendsto 0).comp h
  rw [ofReal_zero] at h'
  refine h'.congr (fun k => ?_)
  simp only [Function.comp]
  rw [Real.rpow_natCast, ofReal_mul, ofReal_log (seq_pos hε k).le, ofReal_pow]

theorem indep2 {R : ENNReal} (hR : 0 < R) (α₁ α₂ c : ℂ) (m : ℕ) (hm : α₁ = α₂ + m)
    (hc : m = 0 → c ≠ 0) {h₁ h₂ : ℂ → ℂ}
    (hh₁ : DifferentiableOn ℂ h₁ (Metric.eball (0 : ℂ) R))
    (hh₂ : DifferentiableOn ℂ h₂ (Metric.eball (0 : ℂ) R)) (h₁0 : h₁ 0 = 1) (h₂0 : h₂ 0 = 1)
    (a b : ℂ) (H : ∀ z ∈ slitDisc R, a * (z ^ α₁ * h₁ z) +
      b * (z ^ α₂ * h₂ z + c * Complex.log z * (z ^ α₁ * h₁ z)) = 0) :
    a = 0 ∧ b = 0 := by
  obtain ⟨ε, hε, hsub, hne⟩ := exists_eps hR hh₁ hh₂ h₁0 h₂0
  have Hz : ∀ z ∈ Metric.ball (0 : ℂ) ε, z ∈ slitPlane →
      a * z ^ m * h₁ z + b * h₂ z + b * c * (Complex.log z * z ^ m) * h₁ z = 0 := by
    intro z hz hzs
    have hz0 : z ≠ 0 := slitPlane_ne_zero hzs
    have H1 := H z ⟨hsub hz, hzs⟩
    have e : z ^ α₁ = z ^ α₂ * z ^ m := by rw [hm, cpow_add _ _ hz0, cpow_natCast]
    rw [e] at H1
    apply mul_left_cancel₀ (cpow_ne (α := α₂) hz0)
    linear_combination H1
  have hx := real_mem (half_pos hε) (half_lt_self hε)
  set x : ℂ := ((ε / 2 : ℝ) : ℂ)
  have hx0 : x ≠ 0 := slitPlane_ne_zero hx.2
  have hb : b = 0 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · by_contra hb
      have hbc : b * c ≠ 0 := mul_ne_zero hb (hc rfl)
      have hg : DifferentiableOn ℂ (fun w => -(a * h₁ w + b * h₂ w) / (b * c * h₁ w))
          (Metric.ball (0 : ℂ) ε) :=
        (((differentiableOn_const _).mul (hh₁.mono hsub)).add
          ((differentiableOn_const _).mul (hh₂.mono hsub))).neg.div
          ((differentiableOn_const _).mul (hh₁.mono hsub))
          (fun z hz => mul_ne_zero hbc (hne z hz).1)
      refine log_ne_holo hε hg (fun z hz hzs => ?_)
      have := Hz z hz hzs
      have h1 := (hne z hz).1
      rw [eq_div_iff (mul_ne_zero hbc h1)]
      simp only [pow_zero, mul_one] at this
      linear_combination this
    · -- limit along x_k → 0
      set xs : ℕ → ℂ := fun k => ((ε / ((k : ℝ) + 2) : ℝ) : ℂ)
      have hxs := seq_tendsto hε
      have hn : Metric.eball (0 : ℂ) R ∈ 𝓝 (0 : ℂ) := Metric.eball_mem_nhds 0 hR
      have c1 : Tendsto (fun k => h₁ (xs k)) atTop (𝓝 1) := by
        rw [← h₁0]; exact (hh₁.differentiableAt hn).continuousAt.tendsto.comp hxs
      have c2 : Tendsto (fun k => h₂ (xs k)) atTop (𝓝 1) := by
        rw [← h₂0]; exact (hh₂.differentiableAt hn).continuousAt.tendsto.comp hxs
      have cp : Tendsto (fun k => xs k ^ m) atTop (𝓝 0) := by
        have := hxs.pow m
        rwa [zero_pow (by omega)] at this
      have cl := log_pow_tendsto hε (m := m) hm1
      have hsum : Tendsto (fun k => a * xs k ^ m * h₁ (xs k) + b * h₂ (xs k) +
          b * c * (Complex.log (xs k) * xs k ^ m) * h₁ (xs k)) atTop
          (𝓝 (a * 0 * 1 + b * 1 + b * c * 0 * 1)) :=
        (((tendsto_const_nhds.mul cp).mul c1).add (tendsto_const_nhds.mul c2)).add
          ((tendsto_const_nhds.mul cl).mul c1)
      have hzero : (fun k => a * xs k ^ m * h₁ (xs k) + b * h₂ (xs k) +
          b * c * (Complex.log (xs k) * xs k ^ m) * h₁ (xs k)) = fun _ => 0 := by
        funext k
        have hk := real_mem (seq_pos hε k) (seq_lt hε k)
        exact Hz _ hk.1 hk.2
      rw [hzero] at hsum
      have := tendsto_nhds_unique hsum tendsto_const_nhds
      simpa using this
  refine ⟨?_, hb⟩
  have := H x ⟨hsub hx.1, hx.2⟩
  rw [hb, zero_mul, add_zero] at this
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h (cpow_ne hx0)
    · exact absurd h (hne x hx.1).1

end FrobAux

-- ===== Main =====
open Complex Filter Topology TeschlODE.Frobenius

namespace FrobAux

lemma sqrt_sq' (x : ℂ) : (x ^ (1 / 2 : ℂ)) ^ 2 = x := by
  have := Complex.cpow_nat_inv_pow x (n := 2) (by norm_num)
  rwa [show ((2 : ℕ) : ℂ)⁻¹ = 1 / 2 by norm_num] at this

lemma sqrt_re_nonneg (x : ℂ) : 0 ≤ (x ^ (1 / 2 : ℂ)).re := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_cpow (by norm_num)]; simp
  · rw [cpow_def_of_ne_zero hx, exp_re]
    apply mul_nonneg (Real.exp_pos _).le
    apply Real.cos_nonneg_of_mem_Icc
    have : (log x * (1 / 2)).im = arg x / 2 := by
      rw [mul_im, log_im]; simp [div_eq_mul_inv]
    rw [this]
    constructor <;> linarith [neg_pi_lt_arg x, arg_le_pi x, Real.pi_pos]

lemma Bnd.shift {g : ℕ → ℂ} {R : ENNReal} (hg : Bnd g R) (m : ℕ) :
    Bnd (fun n => if m ≤ n then g (n - m) else 0) R := by
  intro ρ hρ hρR
  obtain ⟨C, hC⟩ := hg ρ hρ hρR
  refine ⟨|C| * ρ ^ m, fun n => ?_⟩
  show ‖(if m ≤ n then g (n - m) else 0)‖ * ρ ^ n ≤ _
  split_ifs with h
  · have : ρ ^ n = ρ ^ (n - m) * ρ ^ m := by rw [← pow_add, Nat.sub_add_cancel h]
    rw [this, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hC _).trans (le_abs_self _)) (pow_nonneg hρ.le _)
  · simp; positivity

lemma Bnd.zero (R : ENNReal) : Bnd (fun _ => 0) R := fun _ _ _ => ⟨0, fun n => by simp⟩

lemma S_zero_fun (z : ℂ) : S (fun _ => 0) z = 0 := by simp [S]

theorem fuchs_core (p q P Q : ℂ → ℂ) (R : ENNReal) (hR : 0 < R)
    (hP : DifferentiableOn ℂ P (Metric.eball (0 : ℂ) R))
    (hQ : DifferentiableOn ℂ Q (Metric.eball (0 : ℂ) R))
    (hpP : ∀ z ∈ Metric.eball (0 : ℂ) R, z ≠ 0 → z * p z = P z)
    (hqQ : ∀ z ∈ Metric.eball (0 : ℂ) R, z ≠ 0 → z ^ 2 * q z = Q z) :
    ((∀ m : ℕ, (charExponents (P 0) (Q 0)).1 - (charExponents (P 0) (Q 0)).2 ≠ m) →
      ∃ h₁ h₂ : ℂ → ℂ,
        DifferentiableOn ℂ h₁ (Metric.eball (0 : ℂ) R) ∧
        DifferentiableOn ℂ h₂ (Metric.eball (0 : ℂ) R) ∧ h₁ 0 = 1 ∧ h₂ 0 = 1 ∧
        IsSolution p q (slitDisc R) (fun z => z ^ (charExponents (P 0) (Q 0)).1 * h₁ z) ∧
        IsSolution p q (slitDisc R) (fun z => z ^ (charExponents (P 0) (Q 0)).2 * h₂ z) ∧
        ∀ a b : ℂ, (∀ z ∈ slitDisc R,
            a * (z ^ (charExponents (P 0) (Q 0)).1 * h₁ z) +
              b * (z ^ (charExponents (P 0) (Q 0)).2 * h₂ z) = 0) → a = 0 ∧ b = 0) ∧
    (∀ m : ℕ, (charExponents (P 0) (Q 0)).1 - (charExponents (P 0) (Q 0)).2 = m →
      ∃ (h₁ h₂ : ℂ → ℂ) (c : ℂ), (m = 0 → c ≠ 0) ∧
        DifferentiableOn ℂ h₁ (Metric.eball (0 : ℂ) R) ∧
        DifferentiableOn ℂ h₂ (Metric.eball (0 : ℂ) R) ∧ h₁ 0 = 1 ∧ h₂ 0 = 1 ∧
        IsSolution p q (slitDisc R) (fun z => z ^ (charExponents (P 0) (Q 0)).1 * h₁ z) ∧
        IsSolution p q (slitDisc R) (fun z => z ^ (charExponents (P 0) (Q 0)).2 * h₂ z +
          c * Complex.log z * (z ^ (charExponents (P 0) (Q 0)).1 * h₁ z)) ∧
        ∀ a b : ℂ, (∀ z ∈ slitDisc R,
            a * (z ^ (charExponents (P 0) (Q 0)).1 * h₁ z) +
              b * (z ^ (charExponents (P 0) (Q 0)).2 * h₂ z +
                c * Complex.log z * (z ^ (charExponents (P 0) (Q 0)).1 * h₁ z)) = 0) →
            a = 0 ∧ b = 0) := by
  set α₁ := (charExponents (P 0) (Q 0)).1 with hα₁
  set α₂ := (charExponents (P 0) (Q 0)).2 with hα₂
  set sq := ((P 0 - 1) ^ 2 - 4 * Q 0) ^ (1 / 2 : ℂ) with hsq
  have hs : α₁ - α₂ = sq := by rw [hα₁, hα₂, charExponents]; ring
  have hsum : α₁ + α₂ = 1 - P 0 := by rw [hα₁, hα₂, charExponents]; ring
  have hs2 : sq ^ 2 = (P 0 - 1) ^ 2 - 4 * Q 0 := sqrt_sq' _
  have hprod : α₁ * α₂ = Q 0 := by
    have e1 : α₁ = (1 - P 0 + sq) / 2 := by rw [hα₁, charExponents]
    have e2 : α₂ = (1 - P 0 - sq) / 2 := by rw [hα₂, charExponents]
    rw [e1, e2]; linear_combination (-1 / 4 : ℂ) * hs2
  have hre : 0 ≤ (α₁ - α₂).re := by rw [hs]; exact sqrt_re_nonneg _
  have hFn1 : ∀ n : ℕ, Fn α₁ (P 0) (Q 0) n = n * (n + (α₁ - α₂)) := by
    intro n; simp only [Fn]; linear_combination ((α₁ : ℂ) + n) * hsum - hprod
  have hFn2 : ∀ n : ℕ, Fn α₂ (P 0) (Q 0) n = n * (n + -(α₁ - α₂)) := by
    intro n; simp only [Fn]; linear_combination ((α₂ : ℂ) + n) * hsum - hprod
  -- first solution
  set c₁ := rc α₁ (tc P) (tc Q) (fun _ => 0) with hc₁
  obtain ⟨hb1, hL1⟩ := frob_L hP hQ α₁ (α₁ - α₂) (fun _ => 0) (Bnd.zero R) hFn1 rfl
    (fun n hn hn0 => by
      exfalso
      have := congrArg Complex.re hn0
      simp at this
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h' : (α₁ - α₂).re = α₁.re - α₂.re := sub_re _ _
      linarith)
  have hL1' : ∀ z ∈ Metric.eball (0 : ℂ) R, z ^ 2 * S (dS (dS c₁)) z +
      (2 * α₁ + P z) * z * S (dS c₁) z + (α₁ * (α₁ - 1) + α₁ * P z + Q z) * S c₁ z = 0 := by
    intro z hz; have := hL1 z hz; rwa [S_zero_fun, add_zero] at this
  have hdiff1 : DifferentiableOn ℂ (S c₁) (Metric.eball (0 : ℂ) R) := hb1.differentiableOn
  have h10 : S c₁ 0 = 1 := by rw [S_zero, hc₁, rc_zero]
  have hsol1 : IsSolution p q (slitDisc R) (fun z => z ^ α₁ * S c₁ z) :=
    isSol_pow p q P Q R hpP hqQ α₁ (S c₁) (S (dS c₁)) (S (dS (dS c₁)))
      (fun z hz => hb1.hasDerivAt hz) (fun z hz => hb1.dSeq.hasDerivAt hz) hL1'
  refine ⟨fun hnot => ?_, fun m hm => ?_⟩
  · -- Case 1
    set c₂ := rc α₂ (tc P) (tc Q) (fun _ => 0) with hc₂
    obtain ⟨hb2, hL2⟩ := frob_L hP hQ α₂ (-(α₁ - α₂)) (fun _ => 0) (Bnd.zero R) hFn2 rfl
      (fun n hn hn0 => by
        exfalso
        exact hnot n (by linear_combination -hn0))
    have hL2' : ∀ z ∈ Metric.eball (0 : ℂ) R, z ^ 2 * S (dS (dS c₂)) z +
        (2 * α₂ + P z) * z * S (dS c₂) z + (α₂ * (α₂ - 1) + α₂ * P z + Q z) * S c₂ z = 0 := by
      intro z hz; have := hL2 z hz; rwa [S_zero_fun, add_zero] at this
    have h20 : S c₂ 0 = 1 := by rw [S_zero, hc₂, rc_zero]
    refine ⟨S c₁, S c₂, hdiff1, hb2.differentiableOn, h10, h20, hsol1, ?_, ?_⟩
    · exact isSol_pow p q P Q R hpP hqQ α₂ (S c₂) (S (dS c₂)) (S (dS (dS c₂)))
        (fun z hz => hb2.hasDerivAt hz) (fun z hz => hb2.dSeq.hasDerivAt hz) hL2'
    · intro a b H
      exact indep1 hR α₁ α₂ (by exact_mod_cast hnot 0) hdiff1 hb2.differentiableOn h10 h20 a b H
  · -- Case 2
    set G : ℂ → ℂ := fun w => 2 * w * S (dS c₁) w + (2 * α₁ + P w - 1) * S c₁ w with hG
    have hGd : DifferentiableOn ℂ G (Metric.eball (0 : ℂ) R) := by
      refine (((differentiableOn_const _).mul differentiableOn_id).mul
        hb1.dSeq.differentiableOn).add ?_
      exact (((differentiableOn_const _).add hP).sub (differentiableOn_const _)).mul hdiff1
    set g := tc G with hg
    have hG0 : g 0 = m := by
      rw [hg, tc_zero, hG]; simp only [mul_zero, zero_mul, zero_add, h10, mul_one]
      rw [← hm]; linear_combination hsum
    set c20 := rc α₂ (tc P) (tc Q) (fun _ => 0) with hc20
    set cc : ℂ := if m = 0 then 1 else
      -(∑ k ∈ Finset.range m, ((α₂ + k) * tc P (m - k) + tc Q (m - k)) * c20 k) / m with hcc
    set e : ℕ → ℂ := fun n => cc * (if m ≤ n then g (n - m) else 0) with he
    have heb : Bnd e R := ((tc_bnd hGd).shift m).smul cc
    have he0 : e 0 = 0 := by
      rw [he]; simp only
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [if_pos (by omega), h0, Nat.sub_zero, hG0, h0]; simp
      · rw [if_neg (by omega), mul_zero]
    obtain ⟨hb2, hL2⟩ := frob_L hP hQ α₂ (-(α₁ - α₂)) e heb hFn2 he0
      (fun n hn hn0 => by
        have hnm : n = m := by
          have : (n : ℂ) = m := by rw [← hm]; linear_combination hn0
          exact_mod_cast this
        subst hnm
        have hm0 : n ≠ 0 := by omega
        have hcong := rc_congr α₂ (tc P) (tc Q) e (fun _ => 0) n (fun k hk => by
          rw [he]; simp only; rw [if_neg (by omega), mul_zero])
        rw [Finset.sum_congr rfl (fun k hk => by rw [hcong k (Finset.mem_range.mp hk)])]
        rw [he]; simp only
        rw [if_pos le_rfl, Nat.sub_self, hG0, hcc, if_neg hm0, ← hc20]
        have : (n : ℂ) ≠ 0 := by exact_mod_cast hm0
        field_simp
        ring)
    have hSe : ∀ z ∈ Metric.eball (0 : ℂ) R, S e z = cc * z ^ m * G z := by
      intro z hz
      have h1 : HasSum (fun n => (if m ≤ n then g (n - m) else 0) * z ^ n) (z ^ m * G z) := by
        refine hasSum_shift m ((tc_hasSum hGd hz).congr_fun (fun n => ?_)) (fun i hi => ?_)
        · simp [hg]
        · show (if m ≤ i then g (i - m) else 0) = 0
          rw [if_neg (by omega)]
      have h2 := h1.mul_left cc
      have h3 := heb.hasSum hz
      rw [h3.unique (h2.congr_fun (fun n => by rw [he]; simp only; ring))]
      ring
    set c₂ := rc α₂ (tc P) (tc Q) e with hc₂
    have hL2' : ∀ z ∈ Metric.eball (0 : ℂ) R, z ^ 2 * S (dS (dS c₂)) z +
        (2 * α₂ + P z) * z * S (dS c₂) z + (α₂ * (α₂ - 1) + α₂ * P z + Q z) * S c₂ z +
        cc * z ^ m * (2 * z * S (dS c₁) z + (2 * α₁ + P z - 1) * S c₁ z) = 0 := by
      intro z hz; have := hL2 z hz; rw [hSe z hz] at this; exact this
    have h20 : S c₂ 0 = 1 := by rw [S_zero, hc₂, rc_zero]
    have hcne : m = 0 → cc ≠ 0 := fun h0 => by rw [hcc, if_pos h0]; exact one_ne_zero
    have hm' : α₁ = α₂ + m := by linear_combination hm
    refine ⟨S c₁, S c₂, cc, hcne, hdiff1, hb2.differentiableOn, h10, h20, hsol1, ?_, ?_⟩
    · exact isSol_log p q P Q R hpP hqQ α₁ α₂ cc m hm' (S c₁) (S (dS c₁)) (S (dS (dS c₁)))
        (S c₂) (S (dS c₂)) (S (dS (dS c₂))) (fun z hz => hb1.hasDerivAt hz)
        (fun z hz => hb1.dSeq.hasDerivAt hz) (fun z hz => hb2.hasDerivAt hz)
        (fun z hz => hb2.dSeq.hasDerivAt hz) hL1' hL2'
    · intro a b H
      exact indep2 hR α₁ α₂ cc m hm' hcne hdiff1 hb2.differentiableOn h10 h20 a b H

end FrobAux

open TeschlODE.Frobenius in
theorem solution (p q P Q : ℂ → ℂ) (R : ENNReal) (hR : 0 < R)
    (hP : DifferentiableOn ℂ P (Metric.eball (0 : ℂ) R))
    (hQ : DifferentiableOn ℂ Q (Metric.eball (0 : ℂ) R))
    (hpP : ∀ z ∈ Metric.eball (0 : ℂ) R, z ≠ 0 → z * p z = P z)
    (hqQ : ∀ z ∈ Metric.eball (0 : ℂ) R, z ≠ 0 → z ^ 2 * q z = Q z) :
    ((∀ m : ℕ, (charExponents (P 0) (Q 0)).1 - (charExponents (P 0) (Q 0)).2 ≠ m) →
      ∃ h₁ h₂ : ℂ → ℂ,
        DifferentiableOn ℂ h₁ (Metric.eball (0 : ℂ) R) ∧
        DifferentiableOn ℂ h₂ (Metric.eball (0 : ℂ) R) ∧ h₁ 0 = 1 ∧ h₂ 0 = 1 ∧
        IsSolution p q (slitDisc R) (fun z => z ^ (charExponents (P 0) (Q 0)).1 * h₁ z) ∧
        IsSolution p q (slitDisc R) (fun z => z ^ (charExponents (P 0) (Q 0)).2 * h₂ z) ∧
        ∀ a b : ℂ, (∀ z ∈ slitDisc R,
            a * (z ^ (charExponents (P 0) (Q 0)).1 * h₁ z) +
              b * (z ^ (charExponents (P 0) (Q 0)).2 * h₂ z) = 0) → a = 0 ∧ b = 0) ∧
    (∀ m : ℕ, (charExponents (P 0) (Q 0)).1 - (charExponents (P 0) (Q 0)).2 = m →
      ∃ (h₁ h₂ : ℂ → ℂ) (c : ℂ), (m = 0 → c ≠ 0) ∧
        DifferentiableOn ℂ h₁ (Metric.eball (0 : ℂ) R) ∧
        DifferentiableOn ℂ h₂ (Metric.eball (0 : ℂ) R) ∧ h₁ 0 = 1 ∧ h₂ 0 = 1 ∧
        IsSolution p q (slitDisc R) (fun z => z ^ (charExponents (P 0) (Q 0)).1 * h₁ z) ∧
        IsSolution p q (slitDisc R) (fun z => z ^ (charExponents (P 0) (Q 0)).2 * h₂ z +
          c * Complex.log z * (z ^ (charExponents (P 0) (Q 0)).1 * h₁ z)) ∧
        ∀ a b : ℂ, (∀ z ∈ slitDisc R,
            a * (z ^ (charExponents (P 0) (Q 0)).1 * h₁ z) +
              b * (z ^ (charExponents (P 0) (Q 0)).2 * h₂ z +
                c * Complex.log z * (z ^ (charExponents (P 0) (Q 0)).1 * h₁ z)) = 0) →
            a = 0 ∧ b = 0) :=
  FrobAux.fuchs_core p q P Q R hR hP hQ hpP hqQ

