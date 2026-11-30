-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.kestenLowerEnvelopeProbabilityBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:33:33.607035+00:00
-- url     : https://prove2.me/submissions/0f9c23bf-65b1-4040-bfda-17af95cea9e3

import Theorems.hex_01.hex_02.Thm_Kyprianou_Ch07_Bridges_iidConsecutiveBlockSums
import Theorems.hex_20.hex_f5.Thm_Kyprianou_Ch07_Bridges_dyadicBlockCover
import Theorems.hex_fe.hex_c7.Thm_Kyprianou_Ch07_Bridges_kestenSmallIndependentBlockSumBound
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (Z : Nat → Omega → Real) (hm : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (hId : ∀ i, P.map (Z i) = P.map (Z 0))
    (hnon : ∀ i w, 0 ≤ Z i w) (k : Nat) (hk : 0 < k) (x : Real) (hx : 0 < x) :
    let S := fun n w => ∑ i ∈ Finset.range n, Z i w
    P {w | ∃ n : Nat, k ≤ n ∧ S n w / (n:Real) < x / (4*(k:Real))} ≤
      32 * P {w | S k w < x} := by
  classical
  let S := fun n w => ∑ i ∈ Finset.range n, Z i w
  let q := (P {w | S k w < x}).toReal
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hqReal : ENNReal.ofReal q = P {w | S k w < x} :=
    ENNReal.ofReal_toReal (measure_ne_top P _)
  change P {w | ∃ n : Nat, k ≤ n ∧ S n w / (n:Real) < x / (4*(k:Real))} ≤
      32 * P {w | S k w < x}
  by_cases hq : q ≤ 1/4
  · let B := fun j w => ∑ i ∈ Finset.range k, Z (j*k+i) w
    obtain ⟨hb, hbi, hbid, hsum⟩ := Kyprianou.Ch07.Bridges.iidConsecutiveBlockSums P Z hm hi hId k hk
    change (∀ j, Measurable (B j)) at hb
    change iIndepFun B P at hbi
    change (∀ j, P.map (B j) = P.map (B 0)) at hbid
    change (∀ m w, ∑ j ∈ Finset.range m, B j w = S (m*k) w) at hsum
    have hBnon (j : Nat) (w : Omega) : 0 ≤ B j w := Finset.sum_nonneg fun i _ => hnon _ _
    have hB0 : B 0 = S k := by funext w; simp [B,S]
    have hLaw (j : Nat) : (P {w | B j w < x}).toReal = q := by
      have he : P {w | B j w < x} = P {w | B 0 w < x} := by
        change P (B j ⁻¹' Iio x) = P (B 0 ⁻¹' Iio x)
        rw [← Measure.map_apply (hb j) measurableSet_Iio,
            ← Measure.map_apply (hb 0) measurableSet_Iio, hbid j]
      rw [he,hB0]
    let E := fun j : Nat => {w | S (2^j*k) w < (2:Real)^j*x/2}
    have hE (j : Nat) : P (E j) ≤ ENNReal.ofReal (16*q/((2:Real)^j)) := by
      have h := Kyprianou.Ch07.Bridges.kestenSmallIndependentBlockSumBound
        P B hb hbi hBnon x hx q hq hLaw (2^j) (by positivity)
      simp_rw [hsum] at h
      simpa [E] using h
    have hSub : {w | ∃ n : Nat, k ≤ n ∧ S n w / (n:Real) < x / (4*(k:Real))} ⊆ ⋃ j, E j := by
      intro w hw
      obtain ⟨n, hn, hsmall⟩ := hw
      obtain ⟨j,hj1,hj2⟩ := Kyprianou.Ch07.Bridges.dyadicBlockCover k n hk hn
      apply Set.mem_iUnion.mpr
      refine ⟨j,?_⟩
      have hMono : S (2^j*k) w ≤ S n w :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj1) (fun i _ _ => hnon i w)
      have hnR : 0 < (n:Real) := by exact_mod_cast (lt_of_lt_of_le hk hn)
      have hkR : 0 < (k:Real) := by exact_mod_cast hk
      have hupper : (n:Real) < (2:Real)^(j+1)*(k:Real) := by exact_mod_cast hj2
      have hsmall' := (div_lt_iff₀ hnR).mp hsmall
      change S (2^j*k) w < (2:Real)^j*x/2
      refine hMono.trans_lt (hsmall'.trans ?_)
      rw [pow_succ] at hupper
      have ht : x/(4*(k:Real)) * (n:Real) <
          x/(4*(k:Real)) * ((2:Real)^j*2*(k:Real)) :=
        mul_lt_mul_of_pos_left hupper (by positivity)
      have he : x/(4*(k:Real)) * ((2:Real)^j*2*(k:Real)) = (2:Real)^j*x/2 := by
        field_simp
        <;> ring
      rwa [he] at ht
    calc
      _ ≤ P (⋃ j, E j) := measure_mono hSub
      _ ≤ ∑' j, P (E j) := measure_iUnion_le E
      _ ≤ ∑' j : Nat, ENNReal.ofReal (16*q/((2:Real)^j)) := ENNReal.tsum_le_tsum hE
      _ = 32 * P {w | S k w < x} := by
        have he (j : Nat) : ENNReal.ofReal (16*q/((2:Real)^j)) =
            (16 * ENNReal.ofReal q) * (2⁻¹ : ENNReal)^j := by
          rw [ENNReal.ofReal_div_of_pos (by positivity),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num)]
          simp [div_eq_mul_inv,ENNReal.inv_pow]
        simp_rw [he]
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two,hqReal]
        ring
  · have h : (1:ENNReal) ≤ 32 * P {w | S k w < x} := by
      rw [← hqReal, ← ENNReal.ofReal_ofNat (n:=32), ← ENNReal.ofReal_mul (by norm_num)]
      exact_mod_cast ENNReal.ofReal_le_ofReal (show (1:Real) ≤ 32*q by linarith)
    calc
      _ ≤ P Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ ≤ _ := h
