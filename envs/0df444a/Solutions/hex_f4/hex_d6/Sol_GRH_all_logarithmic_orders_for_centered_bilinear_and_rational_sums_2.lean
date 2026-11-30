-- Prove2me | solution 2 for GRH.all_logarithmic_orders_for_centered_bilinear_and_rational_sums
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T02:17:48.356134+00:00
-- url     : https://prove2.me/submissions/2699f6e5-f430-45ee-9eca-064d31f8b483

import Theorems.hex_aa.hex_3b.Thm_GRH_uniform_logarithmic_cancellation_for_bilinear_progressions_and_rational_frequencies
import Theorems.hex_4b.hex_a5.Thm_GRH_uniform_moebius_progressions_at_every_logarithmic_order
import Theorems.hex_59.hex_5f.Thm_GRH_centered_moebius_uniform_large_modulus_range
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter Topology GRH.LogarithmicMoebius GRH.AdditiveMoebiusSpectrum
open GRH.LogMoments

/- The signed fiber identity is adapted from the accepted large-modulus proof.
https://prove2.me/submissions/dc0048dc-5648-4712-8b8c-07d527bc5d09 -/
private theorem prefixIdentity {q : ℕ} (a : ZMod q) (N : ℕ) :
    fiber a N (weight true N) = 2 * GRH.OneSidedMoebius.residue a N.sqrt -
      GRH.OneSidedMoebius.residue a N := by
  classical
  let f := fun k : ℕ => if (k : ZMod q) = a then (ArithmeticFunction.moebius k : ℝ) else 0
  have hset : (range (N+1)).filter (fun k => k ≤ N.sqrt) = range (N.sqrt+1) := by
    ext k
    simp only [mem_filter, mem_range]
    have := Nat.sqrt_le_self N
    omega
  have hp : (∑ k ∈ range (N+1), if k ≤ N.sqrt then f k else 0) =
      GRH.OneSidedMoebius.residue a N.sqrt := by
    rw [← sum_filter, hset]
    rfl
  unfold fiber
  calc
    _ = ∑ k ∈ range (N+1), (2 * (if k ≤ N.sqrt then f k else 0) - f k) := by
      apply sum_congr rfl
      intro k _
      by_cases hr : (k : ZMod q) = a <;> by_cases hk : k ≤ N.sqrt <;>
        simp [f,weight,hr,hk,Nat.lt_of_not_ge,not_lt.mpr]
      all_goals ring
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, hp]; rfl

private theorem sameResidue {q : ℕ} (a : ZMod q) (N : ℕ) :
    GRH.OneSidedMoebius.residue a N = residue a N := by
  have he : range (N+1) = insert 0 (Ioc 0 N) := by ext n; simp
  unfold GRH.OneSidedMoebius.residue residue
  rw [he,sum_insert (by simp)]
  simp

private theorem scaleOne (N : ℕ) : 1 ≤ scale N := by
  unfold scale
  linarith [Real.log_nonneg (by simp : (1:ℝ)≤(N:ℝ)+1)]

private theorem scaleRoot (N : ℕ) : scale N ≤ 2*scale N.sqrt := by
  have h := Nat.succ_le_of_lt (Nat.lt_succ_sqrt' N)
  have h' : (N:ℝ)+1 ≤ ((N.sqrt:ℝ)+1)^2 := by exact_mod_cast h
  have l := Real.log_le_log (by positivity) h'
  rw [Real.log_pow] at l
  unfold scale
  norm_num only [Nat.cast_ofNat] at l
  linarith

/- Grouping by additive characters is adapted from the accepted finite Fourier identities
https://prove2.me/submissions/fce99dad-3a58-411e-96c6-57fd5088a0df and the prime-square filter
https://prove2.me/submissions/ee3f3cdf-1dd7-484d-9427-d6451ad0a244 . -/
private theorem fourierRows (q b N : ℕ) [NeZero q] (s : Bool) :
    ‖transform s N ((b:ℚ)/q)‖ ≤ ∑ a : ZMod q, |fiber a N (weight s N)| := by
  classical
  have phase (n : ℕ) : Complex.exp (2*Real.pi*Complex.I*((n:ℝ)*(((b:ℚ)/q:ℚ):ℝ))) =
      ZMod.stdAddChar ((n:ZMod q)*(b:ZMod q)) := by
    have h := ZMod.stdAddChar_coe (N:=q) ((n*b:ℕ):ℤ)
    push_cast at h
    rw [h]
    push_cast
    congr 1
    ring
  have group : transform s N ((b:ℚ)/q) = ∑ a : ZMod q, (fiber a N (weight s N):ℂ)*ZMod.stdAddChar (a*(b:ZMod q)) := by
    simp only [transform,phase,fiber,Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_zero,
      sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    simp
  rw [group]
  exact (norm_sum_le _ _).trans_eq (by simp [ZMod.stdAddChar_apply,Circle.norm_coe,Real.norm_eq_abs])

private theorem weights (n k : ℕ) : radius n ^ (2*k) = scale n ^ k := by
  rw [pow_mul]
  unfold radius
  rw [Real.sq_sqrt (zero_le_one.trans (scaleOne n))]

private theorem higher_orders (k : ℕ) : ∃ C : ℝ, 0≤C ∧
    (∀ (q : ℕ) [NeZero q] (a : ZMod q) (N : ℕ), |GRH.centeredMoebiusBilinear q a N| * scale N^k ≤ C*N) ∧
    (∀ (q : ℕ) [NeZero q] (b N : ℕ) (s : Bool), ‖transform s N ((b:ℚ)/q)‖ * scale N^k ≤ C*q*N) := by
  classical
  obtain ⟨D,hD,hd⟩ := GRH.uniform_moebius_progressions_at_every_logarithmic_order.2.1 (2*k)
  obtain ⟨K,hK,hk⟩ := GRH.uniform_moebius_progressions_at_every_logarithmic_order.2.2 (2*k)
  let J : ℝ := 2^k
  let E := (1+2*J)*D
  let P := J*K
  have jp : 0≤J := by dsimp [J];positivity
  have ep : 0≤E := by dsimp [E];positivity
  have pp : 0≤P := mul_nonneg jp hK
  have power (N : ℕ) : scale N^k ≤ J*scale N.sqrt^k := by
    simpa only [mul_pow] using pow_le_pow_left₀ (zero_le_one.trans (scaleOne N)) (scaleRoot N) k
  have res (q : ℕ) [NeZero q] (a : ZMod q) (N : ℕ) :
      |residue a N| * scale N^k ≤ D*N := by simpa only [weights] using hd q a N
  have corr (q : ℕ) [NeZero q] (N : ℕ) : correction q N * scale N^k ≤ P^2*N := by
    let H := GRH.reducedMoebiusHarmonic q N.sqrt
    have hh : |H| * scale N.sqrt^k ≤ K*Real.sqrt q := by simpa only [weights] using hk q N.sqrt
    have cap : |H| * scale N^k ≤ P*Real.sqrt q := (mul_le_mul_of_nonneg_left (power N) (abs_nonneg _)).trans
      (by dsimp [P];nlinarith only [mul_le_mul_of_nonneg_left hh jp])
    have sp : 1≤scale N^k := one_le_pow₀ (scaleOne N)
    have small : H^2*scale N^k ≤ (|H| * scale N^k)^2 := by
      rw [mul_pow,sq_abs]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [sp,sq_nonneg (scale N^k-1)]) (sq_nonneg _)
    have sq := small.trans (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (zero_le_one.trans sp)) cap 2)
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) q)] at sq
    have qp : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
    unfold correction
    change (N:ℝ)/q*H^2*scale N^k ≤ _
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply (div_le_iff₀ qp).mpr
    nlinarith only [mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg (α:=ℝ) N)]
  have row (q : ℕ) [NeZero q] (a : ZMod q) (N : ℕ) (s : Bool) :
      |fiber a N (weight s N)| * scale N^k ≤ E*N := by
    cases s with
    | false =>
      have eq : fiber a N (weight false N)=GRH.OneSidedMoebius.residue a N := by
        unfold fiber GRH.OneSidedMoebius.residue
        simp [weight]
      rw [eq,sameResidue]
      exact (res q a N).trans (mul_le_mul_of_nonneg_right (by dsimp [E];nlinarith only [mul_nonneg jp hD] : D≤E) (Nat.cast_nonneg _))
    | true =>
      rw [prefixIdentity,sameResidue,sameResidue]
      have um : (N.sqrt:ℝ) ≤ N := by exact_mod_cast Nat.sqrt_le_self N
      have root : |residue a N.sqrt| * scale N^k ≤ J*(D*(N:ℝ)) := by
        have h := (res q a N.sqrt).trans (mul_le_mul_of_nonneg_left um hD)
        exact (mul_le_mul_of_nonneg_left (power N) (abs_nonneg _)).trans (by
          nlinarith only [mul_le_mul_of_nonneg_left h jp])
      have tri := abs_sub (2*residue a N.sqrt) (residue a N)
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at tri
      dsimp [E]
      nlinarith only [mul_le_mul_of_nonneg_right tri (pow_nonneg (zero_le_one.trans (scaleOne N)) k),root,res q a N]
  refine ⟨E+P^2,by positivity,?_,?_⟩
  · intro q _ a N
    obtain ⟨e,_⟩ := GRH.centered_moebius_uniform_large_modulus_range q a N
    have tri := abs_sub (fiber a N (weight true N)) (correction q N)
    rw [← eq_sub_of_add_eq e,abs_of_nonneg (show 0≤correction q N by unfold correction;positivity)] at tri
    nlinarith only [mul_le_mul_of_nonneg_right tri (pow_nonneg (zero_le_one.trans (scaleOne N)) k),row q a N true,corr q N]
  · intro q _ b N s
    calc
      _ ≤ (∑ a : ZMod q, |fiber a N (weight s N)|)*scale N^k := mul_le_mul_of_nonneg_right (fourierRows q b N s) (pow_nonneg (zero_le_one.trans (scaleOne N)) _)
      _ ≤ ∑ _a : ZMod q, E*(N:ℝ) := by rw [sum_mul];exact sum_le_sum (fun a _ => row q a N s)
      _ = (q:ℝ)*(E*(N:ℝ)) := by simp [ZMod.card]
      _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg P) (mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (Nat.cast_nonneg (α:=ℝ) N))]

private theorem estimates (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    (∀ (q : ℕ) [NeZero q] (a : ZMod q) (N : ℕ),
      |GRH.centeredMoebiusBilinear q a N| * scale N ^ k ≤ C * N) ∧
    (∀ (q : ℕ) [NeZero q] (b N : ℕ) (s : Bool),
      ‖transform s N ((b : ℚ) / q)‖ * scale N ^ k ≤ C * q * N) := by
  by_cases h : k ≤ 1
  · obtain ⟨C, hC, _, hCentered, hTransform, _⟩ :=
      GRH.uniform_logarithmic_cancellation_for_bilinear_progressions_and_rational_frequencies
    have power_le (N : ℕ) : scale N ^ k ≤ scale N := by
      have hp := pow_le_pow_right₀ (scaleOne N) h
      simpa only [pow_one] using hp
    refine ⟨C, hC, ?_, ?_⟩
    · intro q _ a N
      exact (mul_le_mul_of_nonneg_left (power_le N) (abs_nonneg _)).trans <|
        (le_div_iff₀ (lt_of_lt_of_le zero_lt_one (scaleOne N))).mp
          ((hCentered q a N).trans (min_le_right _ _))
    · intro q _ b N s
      exact (mul_le_mul_of_nonneg_left (power_le N) (norm_nonneg _)).trans <|
        (le_div_iff₀ (lt_of_lt_of_le zero_lt_one (scaleOne N))).mp (hTransform q b N s)
  · exact higher_orders k

theorem solution :
    (∀ k : ℕ, ∃ C : ℝ, 0≤C ∧
      (∀ (q : ℕ) [NeZero q] (a : ZMod q) (N : ℕ), |GRH.centeredMoebiusBilinear q a N| * scale N^k ≤ C*N) ∧
      (∀ (q : ℕ) [NeZero q] (b N : ℕ) (s : Bool), ‖transform s N ((b:ℚ)/q)‖ * scale N^k ≤ C*q*N)) ∧
    (∀ A k : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ (q : ℕ) [NeZero q] (b N : ℕ) (s : Bool),
      (q:ℝ) ≤ scale N^A → ‖transform s N ((b:ℚ)/q)‖ * scale N^k ≤ C*N) ∧
    (∀ (q : ℕ) [NeZero q] (a : ZMod q) (k : ℕ), BddAbove (Set.range (coefficient q a k))) := by
  refine ⟨estimates,?_,?_⟩
  · intro A k
    obtain ⟨C,hC,_,h⟩ := estimates (k+A)
    refine ⟨C,hC,?_⟩
    intro q _ b N s small
    apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans_le (scaleOne N)) A)
    have cap := h q b N s
    rw [pow_add] at cap
    nlinarith only [cap,mul_le_mul_of_nonneg_left small (mul_nonneg hC (Nat.cast_nonneg (α:=ℝ) N))]
  · intro q _ a k
    obtain ⟨C,hC,h,_⟩ := estimates k
    refine ⟨C,?_⟩
    rintro _ ⟨n,rfl⟩
    unfold coefficient
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    have l := Real.log_nonneg (by simp : (1:ℝ)≤(n:ℝ)+1)
    have p := pow_le_pow_left₀ l (by unfold scale;linarith : Real.log ((n:ℝ)+1)≤scale n) k
    exact (mul_le_mul_of_nonneg_left p (abs_nonneg _)).trans ((h q a n).trans (by linarith))
