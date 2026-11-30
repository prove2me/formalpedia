-- Prove2me | solution 1 for GRH.exceptional_prime_classes_for_square_block_power_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T15:02:57.40971+00:00
-- url     : https://prove2.me/submissions/f3146597-b02b-489a-9443-ce7290130a8b

import Definitions.hex_37.hex_5d.Def_GRH_MaximalMoebius
import Theorems.hex_fe.hex_c8.Thm_GRH_maximal_prime_residue_energy_of_the_square_moebius_residual
import Theorems.hex_99.hex_bd.Thm_GRH_centered_moebius_mertens_remainder
import Theorems.hex_a6.hex_fc.Thm_GRH_centered_moebius_three_fifths_bound_with_iterated_logarithm_loss
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset GRH.MaximalMoebius

/- Specialize the square comparison in the previous sampling proof to the principal term.
https://prove2.me/theorems/5cb8dc52-a859-486d-b1ac-6309be44f966 -/
private theorem ordinarySquare (v : ℕ) :
    |squareResidual 1 0 v| ≤ |GRH.centeredMoebiusBilinear 1 0 (v^2)|+2*(v:ℝ) := by
  let R := squareResidual 1 0 v
  let B := GRH.centeredMoebiusBilinear 1 0 (v^2)
  have h := (GRH.centered_moebius_mertens_remainder 1 0 (v^2)).2
  change |B+(GRH.OneSidedMoebius.residue (0:ZMod 1) (v^2)+1/((1:ℕ):ℝ)*((v^2:ℕ):ℝ)*
    (GRH.reducedMoebiusHarmonic 1 (v^2).sqrt)^2)| ≤ 2*((v^2).sqrt:ℝ) at h
  rw [Nat.sqrt_eq',Nat.cast_pow] at h
  have hb : |B+R| ≤ 2*(v:ℝ) := by
    convert h using 2
    dsimp only [R,squareResidual]
    push_cast
    ring
  have tri : |R| ≤ |B+R|+|B| := by simpa only [add_sub_cancel_left] using abs_sub (B+R) B
  change |R| ≤ |B|+_
  linarith only [tri,hb]

private theorem principalShare (c K σ : ℝ) (hK : 0 ≤ K) (hs : (1/2:ℝ) ≤ σ)
    (hB : ∀ N : ℕ, |GRH.centeredMoebiusBilinear 1 0 N| * endpointWeight c N ≤ K*((N:ℝ)+1))
    (p : Nat.Primes) (v : ℕ)
    (cond : ((v:ℝ)^2+1)^(1-σ) ≤ (p.val:ℝ)*endpointWeight c (v^2)) :
    |squareResidual 1 0 v|/(p.val:ℝ) ≤ (K+2)*((v:ℝ)^2+1)^σ := by
  let Y := (v:ℝ)^2+1
  let B := GRH.centeredMoebiusBilinear 1 0 (v^2)
  let W := endpointWeight c (v^2)
  have hy : 0 < Y := by dsimp [Y];positivity
  have hpow : 0 < Y^σ := Real.rpow_pos_of_pos hy _
  have hW : 0 < W := Real.exp_pos _
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  have hp1 : (1:ℝ) ≤ p.val := by exact_mod_cast p.property.one_lt.le
  have hdata := hB (v^2)
  rw [Nat.cast_pow] at hdata
  change |B| * W ≤ K*Y at hdata
  change Y^(1-σ) ≤ (p.val:ℝ)*W at cond
  have hsplit : Y^(1-σ)*Y^σ=Y := by rw [← Real.rpow_add hy,sub_add_cancel,Real.rpow_one]
  have hscaled : K*Y ≤ ((K*Y^σ)*p.val)*W := by
    calc
      _ = K*(Y^(1-σ)*Y^σ) := by rw [hsplit]
      _ ≤ K*(((p.val:ℝ)*W)*Y^σ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cond hpow.le) hK
      _ = _ := by ring
  have principal : |B| ≤ (K*Y^σ)*p.val := (mul_le_mul_iff_left₀ hW).mp (hdata.trans hscaled)
  have hv : (v:ℝ) ≤ Y^σ := by
    calc
      _ ≤ Real.sqrt Y := (Real.le_sqrt (by positivity) hy.le).mpr (by dsimp [Y];linarith)
      _ ≤ _ := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by dsimp [Y];simp) hs
  have hvp : (v:ℝ) ≤ Y^σ*p.val := hv.trans (le_mul_of_one_le_right hpow.le hp1)
  apply (div_le_iff₀ hp).mpr
  have h := ordinarySquare v
  change |squareResidual 1 0 v| ≤ |B|+2*(v:ℝ) at h
  change |squareResidual 1 0 v| ≤ (K+2)*Y^σ*p.val
  nlinarith only [h,principal,hvp]

theorem solution : ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ (Q J : ℕ), 0 < Q → ∀ P : Finset Nat.Primes,
    (∀ p ∈ P, Q < p.val ∧ p.val ≤ 2*Q) → ∀ σ : ℝ, (1/2:ℝ) ≤ σ → σ ≤ 1 →
    let X := (2:ℝ)^J
    (Q:ℝ)*((X/4)^σ)^2*
      ((exceptionalClasses P (2^J) (fun i v =>
        X/4 ≤ (v:ℝ)^2 ∧
        ((v:ℝ)^2+1)^(1-σ) ≤ (i.1.val:ℝ)*endpointWeight c (v^2) ∧
        K*((v:ℝ)^2+1)^σ < |primeResidual i v|)).card:ℝ) ≤ energyBound Q J := by
  classical
  obtain ⟨c,hc,K,hK,_,centered,_,_⟩ := GRH.centered_moebius_three_fifths_bound_with_iterated_logarithm_loss 1
  refine ⟨c,hc,K+3,by linarith,?_⟩
  intro Q J hQ P hP σ hs _hone
  let X := (2:ℝ)^J
  let T := (X/4)^σ
  have hT : 0 ≤ T := Real.rpow_nonneg (by dsimp [X];positivity) _
  let bad := exceptionalClasses P (2^J) (fun i v =>
    X/4 ≤ (v:ℝ)^2 ∧ ((v:ℝ)^2+1)^(1-σ) ≤ (i.1.val:ℝ)*endpointWeight c (v^2) ∧
    (K+3)*((v:ℝ)^2+1)^σ < |primeResidual i v|)
  let rel := exceptionalClasses P (2^J) (fun i v => T < |relativeResidual i v|)
  have sub : bad ⊆ rel := by
    intro i hi
    obtain ⟨hrow,v,hv,hlo,cond,fail⟩ := mem_filter.mp hi
    apply mem_filter.mpr
    refine ⟨hrow,v,hv,?_⟩
    let Y := (v:ℝ)^2+1
    have mon : T ≤ Y^σ := Real.rpow_le_rpow (by dsimp [X];positivity)
      (by dsimp [Y];linarith only [hlo]) (by linarith only [hs])
    have principal := principalShare c K σ hK hs (centered 0) i.1 v cond
    have pos : 0 < (i.1.val:ℝ) := by exact_mod_cast i.1.property.pos
    have tri : |primeResidual i v| ≤ |relativeResidual i v|+|squareResidual 1 0 v|/i.1.val := by
      unfold relativeResidual
      rw [show |squareResidual 1 0 v|/i.1.val=|squareResidual 1 0 v/(i.1.val:ℝ)| by rw [abs_div,abs_of_pos pos]]
      simpa only [sub_add_cancel] using
        abs_add_le (primeResidual i v-squareResidual 1 0 v/(i.1.val:ℝ)) (squareResidual 1 0 v/(i.1.val:ℝ))
    change (K+3)*Y^σ < |primeResidual i v| at fail
    change |squareResidual 1 0 v|/(i.1.val:ℝ) ≤ (K+2)*Y^σ at principal
    change T < |relativeResidual i v|
    linarith only [fail,tri,principal,mon]
  change (Q:ℝ)*T^2*(bad.card:ℝ) ≤ energyBound Q J
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card sub) (by positivity)).trans
    ((GRH.maximal_prime_residue_energy_of_the_square_moebius_residual Q J hQ P hP).2 T hT)
