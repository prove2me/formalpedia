-- Prove2me | solution 1 for Auto.mainBumpOneLong
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:11:53.297881+00:00
-- url     : https://prove2.me/submissions/dc511262-87f4-4bdd-a65e-3fa37415a89b

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_9b.hex_fb.Thm_Auto_mainBumpOneLongOne
public import Theorems.hex_1d.hex_26.Thm_Auto_mainBumpOneLongTwo
public import Theorems.hex_00.hex_de.Thm_Auto_aux_mainBumpOneLong_average_aestronglyMeasurable
public import Theorems.hex_80.hex_cf.Thm_Auto_aux_mainBumpOneLong_ennreal_add_sq_le
public import Theorems.hex_a4.hex_fb.Thm_Auto_aux_mainBumpOneLong_one_nonneg
public import Theorems.hex_de.hex_39.Thm_Auto_aux_mainBumpOneLong_two_nonneg
public import Theorems.hex_54.hex_ec.Thm_Auto_aux_mainBumpOneLong_shifted_dyadic_chain

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (phi0 phi1 : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    (f : ReductionNormalizedTuple n) :
    aux_dyadicVariationBound (C_mainBumpOneLong n) (fun x ↦ phi0 x) f.1 := by
  unfold aux_dyadicVariationBound aux_dyadicJumpEnergy twistedDyadicJumpEnergy
  intro J hJ k
  let P : ℝ≥0∞ := ENNReal.ofReal ((J : ℝ) ^ variationExponent n)
  let a : Fin J → ℝ≥0∞ := fun j ↦
    eLpNorm
      (fun x ↦ twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.succ)) (fun u ↦ phi0 u)
            (fun i y ↦ f.1 i y) x -
          twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.succ)) (fun u ↦ phi1 u)
            (fun i y ↦ f.1 i y) x)
      2 volume
  let b : Fin J → ℝ≥0∞ := fun j ↦
    eLpNorm
      (fun x ↦ twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc)) (fun u ↦ phi0 u)
            (fun i y ↦ f.1 i y) x -
          twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.succ)) (fun u ↦ phi1 u)
            (fun i y ↦ f.1 i y) x)
      2 volume
  let d : Fin J → ℝ≥0∞ := fun j ↦
    eLpNorm
      (fun x ↦ twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.succ)) (fun u ↦ phi0 u)
            (fun i y ↦ f.1 i y) x -
          twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc)) (fun u ↦ phi0 u)
            (fun i y ↦ f.1 i y) x)
      2 volume
  have htri (j : Fin J) : d j ≤ a j + b j := by
    dsimp [a, b, d]
    calc
      eLpNorm
          (fun x ↦ twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.succ)) (fun u ↦ phi0 u)
                (fun i y ↦ f.1 i y) x -
              twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc)) (fun u ↦ phi0 u)
                (fun i y ↦ f.1 i y) x)
          2 volume =
          eLpNorm
            ((fun x ↦ twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.succ)) (fun u ↦ phi0 u)
                  (fun i y ↦ f.1 i y) x -
                twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.succ)) (fun u ↦ phi1 u)
                  (fun i y ↦ f.1 i y) x) -
              (fun x ↦ twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc)) (fun u ↦ phi0 u)
                  (fun i y ↦ f.1 i y) x -
                twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.succ)) (fun u ↦ phi1 u)
                  (fun i y ↦ f.1 i y) x))
            2 volume := by
              congr 1
              funext x
              simp only [Pi.sub_apply]
              ring
      _ ≤ _ := eLpNorm_sub_le
        ((aux_mainBumpOneLong_average_aestronglyMeasurable phi0 f.1
          ((2 : ℝ) ^ (k.1 j.succ))).sub
          (aux_mainBumpOneLong_average_aestronglyMeasurable phi1 f.1
            ((2 : ℝ) ^ (k.1 j.succ))))
        ((aux_mainBumpOneLong_average_aestronglyMeasurable phi0 f.1
          ((2 : ℝ) ^ (k.1 j.castSucc))).sub
          (aux_mainBumpOneLong_average_aestronglyMeasurable phi1 f.1
            ((2 : ℝ) ^ (k.1 j.succ))))
        (by norm_num)
  have hpoint (j : Fin J) : d j ^ 2 ≤
      2 * (a j ^ 2 + b j ^ 2) := by
    calc
      d j ^ 2 ≤ (a j + b j) ^ 2 :=
        pow_le_pow_left₀ bot_le (htri j) 2
      _ ≤ 2 * (a j ^ 2 + b j ^ 2) := by
        simpa [ENNReal.rpow_two] using aux_mainBumpOneLong_ennreal_add_sq_le (a j) (b j)
  have hsum : (∑ j : Fin J, d j ^ 2) ≤
      2 * (∑ j : Fin J, a j ^ 2) +
        2 * (∑ j : Fin J, b j ^ 2) := by
    calc
      (∑ j : Fin J, d j ^ 2) ≤
          ∑ j : Fin J, 2 * (a j ^ 2 + b j ^ 2) := by
            exact Finset.sum_le_sum fun j _ ↦ hpoint j
      _ = 2 * (∑ j : Fin J, a j ^ 2) +
          2 * (∑ j : Fin J, b j ^ 2) := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  obtain ⟨q, hq⟩ := aux_mainBumpOneLong_shifted_dyadic_chain k
  have hOne : (∑ j : Fin J, a j ^ 2) ≤
      ENNReal.ofReal (C_mainBumpOneLongOne n) * P := by
    dsimp [a, P]
    simpa [hq] using mainBumpOneLongOne hn phi0 phi1 hpair f J hJ q
  have hTwo : (∑ j : Fin J, b j ^ 2) ≤
      ENNReal.ofReal (C_mainBumpOneLongTwo n) * P := by
    dsimp [b, P]
    simpa using mainBumpOneLongTwo hn phi0 phi1 hpair f J hJ k
  have hC1 : 0 ≤ C_mainBumpOneLongOne n := aux_mainBumpOneLong_one_nonneg n
  have hC2 : 0 ≤ C_mainBumpOneLongTwo n := aux_mainBumpOneLong_two_nonneg n
  change (∑ j : Fin J, d j ^ 2) ≤
    ENNReal.ofReal (C_mainBumpOneLong n) * P
  calc
    (∑ j : Fin J, d j ^ 2) ≤
        2 * (∑ j : Fin J, a j ^ 2) +
          2 * (∑ j : Fin J, b j ^ 2) := hsum
    _ ≤ 2 * (ENNReal.ofReal (C_mainBumpOneLongOne n) * P) +
          2 * (ENNReal.ofReal (C_mainBumpOneLongTwo n) * P) := by
            gcongr
    _ = (2 * ENNReal.ofReal (C_mainBumpOneLongOne n) +
          2 * ENNReal.ofReal (C_mainBumpOneLongTwo n)) * P := by ring
    _ = ENNReal.ofReal (C_mainBumpOneLong n) * P := by
      unfold C_mainBumpOneLong
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [ENNReal.ofReal_add]
      · norm_num
        ring
      · exact hC1
      · exact hC2
end Auto
