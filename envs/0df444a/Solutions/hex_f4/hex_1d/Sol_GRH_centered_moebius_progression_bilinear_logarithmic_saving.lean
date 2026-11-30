-- Prove2me | solution 1 for GRH.centered_moebius_progression_bilinear_logarithmic_saving
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T06:51:45.242899+00:00
-- url     : https://prove2.me/submissions/2f3b9979-cdd5-43b8-92b0-79a2c05f88ab

import Theorems.hex_8d.hex_e0.Thm_GRH_unconditional_logarithmic_saving_in_reduced_moebius_progressions
import Theorems.hex_f5.hex_98.Thm_GRH_coprime_moebius_reciprocal_sums_decay_logarithmically
import Theorems.hex_59.hex_5f.Thm_GRH_centered_moebius_uniform_large_modulus_range
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter Topology GRH.LogarithmicMoebius GRH.AdditiveMoebiusSpectrum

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

theorem solution (q : ℕ) [NeZero q] :
    ∃ C : ℝ, 0 ≤ C ∧
    (∀ N : ℕ, 0 ≤ GRH.AdditiveMoebiusSpectrum.correction q N ∧
      GRH.AdditiveMoebiusSpectrum.correction q N*(scale N)^2 ≤ C*(N:ℝ)/q) ∧
    (∀ (a : ZMod q), IsUnit a → ∀ N : ℕ, |GRH.centeredMoebiusBilinear q a N| ≤
      min (2*(N:ℝ)/q+1) (C*(N:ℝ)/scale N)) ∧
    (∀ ε : ℝ, 0<ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a : ZMod q, IsUnit a →
      |GRH.centeredMoebiusBilinear q a N| ≤ ε*(N:ℝ)) := by
  obtain ⟨D,hD,hd⟩ := GRH.unconditional_logarithmic_saving_in_reduced_moebius_progressions q
  obtain ⟨K,hK,hk⟩ := GRH.coprime_moebius_reciprocal_sums_decay_logarithmically q
  let C := 5*D+4*K^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hK' : 4*K^2 ≤ C := by dsimp [C]; linarith
  have hq : (1:ℝ) ≤ q := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hc (N : ℕ) : 0 ≤ correction q N ∧ correction q N*(scale N)^2 ≤ 4*K^2*(N:ℝ)/q := by
    let H := GRH.reducedMoebiusHarmonic q N.sqrt
    have hl := hk N.sqrt
    change |H| * scale N.sqrt ≤ K at hl
    have eq : |H| * scale N ≤ 2*K := by
      calc
        _ ≤ |H| *(2*scale N.sqrt) := mul_le_mul_of_nonneg_left (scaleRoot N) (abs_nonneg _)
        _ ≤ _ := by linarith only [hl]
    have hz : 0 ≤ |H| * scale N := mul_nonneg (abs_nonneg _) (zero_le_one.trans (scaleOne N))
    have sqr := pow_le_pow_left₀ hz eq 2
    rw [mul_pow,sq_abs] at sqr
    refine ⟨by unfold correction; positivity,?_⟩
    calc
      _ = ((N:ℝ)/q)*(H^2*(scale N)^2) := by unfold correction; dsimp [H]; ring
      _ ≤ ((N:ℝ)/q)*(2*K)^2 := mul_le_mul_of_nonneg_left sqr (by positivity)
      _ = _ := by ring
  have ha (a : ZMod q) (hu : IsUnit a) (N : ℕ) : |GRH.centeredMoebiusBilinear q a N| * scale N ≤ C*(N:ℝ) := by
    have e := (GRH.centered_moebius_uniform_large_modulus_range q a N).1
    rw [prefixIdentity,sameResidue,sameResidue] at e
    have d (m : ℕ) : |residue a m| * scale m ≤ D*(m:ℝ) := by simpa only [hu.unit_spec] using (hd hu.unit m).2
    have root : |residue a N.sqrt| * scale N ≤ 2*(D*(N:ℝ)) := by
      have um : (N.sqrt:ℝ) ≤ N := by exact_mod_cast Nat.sqrt_le_self N
      calc
        _ ≤ |residue a N.sqrt| *(2*scale N.sqrt) := mul_le_mul_of_nonneg_left (scaleRoot N) (abs_nonneg _)
        _ ≤ 2*(D*(N.sqrt:ℝ)) := by linarith only [d N.sqrt]
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left um hD) (by norm_num)
    have corr : correction q N*scale N ≤ 4*K^2*(N:ℝ) := by
      have le := mul_le_mul_of_nonneg_left (show scale N ≤ (scale N)^2 by nlinarith [scaleOne N]) (hc N).1
      exact le.trans ((hc N).2.trans (div_le_self (by positivity) hq))
    have v : GRH.centeredMoebiusBilinear q a N = (2*residue a N.sqrt-residue a N)-correction q N := by linarith only [e]
    have tri : |GRH.centeredMoebiusBilinear q a N| ≤ 2*|residue a N.sqrt|+|residue a N|+correction q N := by
      rw [v]
      apply (abs_sub _ _).trans
      rw [abs_of_nonneg (hc N).1]
      have triangle := abs_sub (2*residue a N.sqrt) (residue a N)
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at triangle
      exact add_le_add triangle le_rfl
    have h := mul_le_mul_of_nonneg_right tri (zero_le_one.trans (scaleOne N))
    dsimp [C]
    linarith only [h,root,d N,corr]
  refine ⟨C,hC,fun N => ⟨(hc N).1,((hc N).2.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK' (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))⟩,?_,?_⟩
  · intro a hu N
    exact le_min (GRH.centered_moebius_uniform_large_modulus_range q a N).2.1
      ((le_div_iff₀ (zero_lt_one.trans_le (scaleOne N))).mpr (ha a hu N))
  · intro ε hε
    have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have hl : Tendsto (fun n : ℕ => scale n) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 (Real.tendsto_log_atTop.comp hn)
    obtain ⟨N₀,h₀⟩ := eventually_atTop.mp (hl.eventually_ge_atTop (C/ε))
    refine ⟨N₀,fun N hN a hu => ?_⟩
    have he := (div_le_iff₀ hε).mp (h₀ N hN)
    have res : |GRH.centeredMoebiusBilinear q a N| * scale N ≤ (ε*(N:ℝ))*scale N :=
      (ha a hu N).trans (by nlinarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) N)])
    exact le_of_mul_le_mul_right res (zero_lt_one.trans_le (scaleOne N))
