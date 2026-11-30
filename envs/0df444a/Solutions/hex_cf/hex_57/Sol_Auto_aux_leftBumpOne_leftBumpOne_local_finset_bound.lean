-- Prove2me | solution 1 for Auto.aux_leftBumpOne_leftBumpOne_local_finset_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:08:09.437392+00:00
-- url     : https://prove2.me/submissions/73f7d3b0-9b03-438b-b027-a15672a4e06a

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_6b.hex_54.Thm_Auto_leftBumpOneShortOne
public import Theorems.hex_2f.hex_e9.Thm_Auto_leftBumpOneShortTwo
public import Theorems.hex_64.hex_8c.Thm_Auto_aux_leftBumpOne_local_variation_product
public import Theorems.hex_a9.hex_26.Thm_Auto_aux_leftBumpOne_weighted_energy_bound
public import Theorems.hex_60.hex_19.Thm_Auto_aux_leftBumpOne_leftBumpOne_weight_identity
public import Theorems.hex_6b.hex_56.Thm_Auto_aux_leftBumpOne_leftBumpOne_weight_nonzero
public import Theorems.hex_51.hex_4c.Thm_Auto_aux_leftBumpOne_leftBumpOne_weight_not_top
public import Theorems.hex_7e.hex_b6.Thm_Auto_aux_leftBumpOne_leftBumpOne_Tweight_nonzero
public import Theorems.hex_9e.hex_1b.Thm_Auto_aux_leftBumpOne_leftBumpOne_Tweight_not_top
public import Theorems.hex_27.hex_1b.Thm_Auto_aux_leftBumpOne_finset_sqrt_mul_sqrt_le
public import Theorems.hex_cd.hex_1b.Thm_Auto_aux_leftBumpOne_finset_sum_as_dyadic_chain
public import Theorems.hex_9c.hex_5f.Thm_Auto_aux_leftBumpOne_card_power_bound
public import Theorems.hex_ad.hex_ea.Thm_Auto_aux_leftBumpOne_ofReal_sqrt_rpow_product
public import Theorems.hex_94.hex_99.Thm_Auto_aux_leftBumpOne_short_one_nonneg
public import Theorems.hex_ba.hex_2c.Thm_Auto_aux_leftBumpOne_short_two_nonneg
public import Theorems.hex_08.hex_be.Thm_Auto_aux_leftBumpOne_T_eq_tBump
public import Theorems.hex_88.hex_f1.Thm_Auto_phiFourSchwartz_apply


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (b : windowBasedBumpFunctions) (f : ReductionNormalizedTuple n) (k : ℤ)
    (hk : k ≤ -1) (J : ℕ) (hJ : 0 < J)
    (κ : Finset ℤ) (hcard : κ.card ≤ J + 1) :
    ∑ ell ∈ κ,
      (finiteVariationSeminorm
        (fun s : aux_dyadicInterval ell ↦
          aux_leftBumpOne_averageLp hn (phiFourSchwartz b k) f (s : ℝ)) 2 J) ^ (2 : ℝ) ≤
      16 * ENNReal.ofReal
        (Real.sqrt (C_leftBumpOneShortOne n) *
          Real.sqrt (C_leftBumpOneShortTwo n) * Real.rpow 2 ((k : ℝ) / 2)) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
  classical
  let phi : SchwartzMap ℝ ℝ := phiFourSchwartz b k
  let psi : SchwartzMap ℝ ℝ :=
    SchwartzMap.smulLeftCLM ℝ (fun q : ℝ ↦ q) phi
  let tau : SchwartzMap ℝ ℝ := SchwartzMap.derivCLM ℝ ℝ psi
  have hphi : (phi : ℝ → ℝ) = windowBasedBumpFunctions.phiFour b k := by
    funext x
    exact phiFourSchwartz_apply b k x
  have htau : (tau : ℝ → ℝ) = aux_tBump phi := by
    funext z
    change SchwartzMap.derivCLM ℝ ℝ psi z = aux_tBump phi z
    simp only [SchwartzMap.derivCLM_apply, aux_tBump]
    congr 1
    funext z
    rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
    simp only [smul_eq_mul]
  let Iphi : ℤ → ℝ≥0∞ := fun ell ↦
    ∫⁻ t in Set.Icc (1 : ℝ) 2,
      eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ ell * t) (fun q ↦ phi q)
        (fun i y ↦ f.1 i y)) 2 volume ^ (2 : ℝ) * ENNReal.ofReal t⁻¹
  let Itau : ℤ → ℝ≥0∞ := fun ell ↦
    ∫⁻ t in Set.Icc (1 : ℝ) 2,
      eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ ell * t) (fun q ↦ tau q)
        (fun i y ↦ f.1 i y)) 2 volume ^ (2 : ℝ) * ENNReal.ofReal t⁻¹
  let X : ℝ≥0∞ := ∑ ell ∈ κ, Iphi ell
  let Y : ℝ≥0∞ := ∑ ell ∈ κ, Itau ell
  let P : ℝ≥0∞ := ENNReal.ofReal ((J : ℝ) ^ variationExponent n)
  let w1 : ℝ≥0∞ := ENNReal.ofReal (Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2))
  let w2 : ℝ≥0∞ := ENNReal.ofReal (Real.rpow 2 ((k : ℝ) / 2))
  have hTtau : Auto.aux_T
      (windowBasedBumpFunctions.phiFour b k) = (tau : ℝ → ℝ) := by
    calc
      Auto.aux_T (windowBasedBumpFunctions.phiFour b k) =
          aux_tBump phi := by
            rw [← hphi]
            exact aux_leftBumpOne_T_eq_tBump phi
      _ = (tau : ℝ → ℝ) := htau.symm
  by_cases hκ : κ.Nonempty
  · obtain ⟨K, hK, hKcard, q, hsum⟩ := aux_leftBumpOne_finset_sum_as_dyadic_chain κ hκ
    have hKle : K ≤ J + 1 := by simpa [hKcard] using hcard
    have hpow := aux_leftBumpOne_card_power_bound hn hJ hKle
    have hshortOne := leftBumpOneShortOne hn b f k hk K hK q
    have hshortTwo := leftBumpOneShortTwo hn b f k hk K hK q
    rw [hTtau] at hshortTwo
    have hX : w1 * X ≤ 2 * ENNReal.ofReal (C_leftBumpOneShortOne n) * P := by
      calc
        w1 * X = ∑ ell ∈ κ, w1 * Iphi ell := by
          dsimp [X]
          rw [Finset.mul_sum]
        _ = ∑ j : Fin K, w1 * Iphi (q.1 j.castSucc) := hsum (fun ell ↦ w1 * Iphi ell)
        _ ≤ ENNReal.ofReal (C_leftBumpOneShortOne n) *
            ENNReal.ofReal ((K : ℝ) ^ variationExponent n) := by
          simpa [w1, Iphi, hphi, ENNReal.rpow_two, mul_comm] using hshortOne
        _ ≤ ENNReal.ofReal (C_leftBumpOneShortOne n) * (2 * P) := by
          gcongr
        _ = 2 * ENNReal.ofReal (C_leftBumpOneShortOne n) * P := by ring
    have hY : w2 * Y ≤ 2 * ENNReal.ofReal (C_leftBumpOneShortTwo n) * P := by
      calc
        w2 * Y = ∑ ell ∈ κ, w2 * Itau ell := by
          dsimp [Y]
          rw [Finset.mul_sum]
        _ = ∑ j : Fin K, w2 * Itau (q.1 j.castSucc) := hsum (fun ell ↦ w2 * Itau ell)
        _ ≤ ENNReal.ofReal (C_leftBumpOneShortTwo n) *
            ENNReal.ofReal ((K : ℝ) ^ variationExponent n) := by
          simpa [w2, Itau, ENNReal.rpow_two, mul_comm] using hshortTwo
        _ ≤ ENNReal.ofReal (C_leftBumpOneShortTwo n) * (2 * P) := by
          gcongr
        _ = 2 * ENNReal.ofReal (C_leftBumpOneShortTwo n) * P := by ring
    have hlocal :
        ∑ ell ∈ κ,
          (finiteVariationSeminorm
            (fun s : aux_dyadicInterval ell ↦
              aux_leftBumpOne_averageLp hn phi f (s : ℝ)) 2 J) ^ (2 : ℝ) ≤
          8 * X ^ ((2 : ℝ)⁻¹) * Y ^ ((2 : ℝ)⁻¹) := by
      calc
        ∑ ell ∈ κ,
          (finiteVariationSeminorm
            (fun s : aux_dyadicInterval ell ↦
              aux_leftBumpOne_averageLp hn phi f (s : ℝ)) 2 J) ^ (2 : ℝ) ≤
            ∑ ell ∈ κ, 8 * Iphi ell ^ ((2 : ℝ)⁻¹) * Itau ell ^ ((2 : ℝ)⁻¹) := by
              apply Finset.sum_le_sum
              intro ell hell
              have h := aux_leftBumpOne_local_variation_product hn phi tau htau f J ell
              simpa only [Iphi, Itau] using h
        _ = 8 * (∑ ell ∈ κ, Iphi ell ^ ((2 : ℝ)⁻¹) * Itau ell ^ ((2 : ℝ)⁻¹)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro ell _
              ring
        _ ≤ 8 * (X ^ ((2 : ℝ)⁻¹) * Y ^ ((2 : ℝ)⁻¹)) := by
              gcongr
              simpa only [X, Y] using aux_leftBumpOne_finset_sqrt_mul_sqrt_le κ Iphi Itau
        _ = 8 * X ^ ((2 : ℝ)⁻¹) * Y ^ ((2 : ℝ)⁻¹) := by ring
    have hweight : w1⁻¹ ^ ((2 : ℝ)⁻¹) * w2⁻¹ ^ ((2 : ℝ)⁻¹) = w2 := by
      simpa only [w1, w2] using aux_leftBumpOne_leftBumpOne_weight_identity k
    have hweighted := aux_leftBumpOne_weighted_energy_bound
      w1 w2 w2 (ENNReal.ofReal (C_leftBumpOneShortOne n))
      (ENNReal.ofReal (C_leftBumpOneShortTwo n)) P X Y
      (by simpa only [w1] using aux_leftBumpOne_leftBumpOne_weight_nonzero k)
      (by simpa only [w1] using aux_leftBumpOne_leftBumpOne_weight_not_top k)
      (by simpa only [w2] using aux_leftBumpOne_leftBumpOne_Tweight_nonzero k)
      (by simpa only [w2] using aux_leftBumpOne_leftBumpOne_Tweight_not_top k)
      hweight hX hY
    have hconstants :
        w2 * ENNReal.ofReal (C_leftBumpOneShortOne n) ^ ((2 : ℝ)⁻¹) *
          ENNReal.ofReal (C_leftBumpOneShortTwo n) ^ ((2 : ℝ)⁻¹) =
        ENNReal.ofReal
          (Real.sqrt (C_leftBumpOneShortOne n) *
            Real.sqrt (C_leftBumpOneShortTwo n) * Real.rpow 2 ((k : ℝ) / 2)) := by
      exact aux_leftBumpOne_ofReal_sqrt_rpow_product
        (C_leftBumpOneShortOne n) (C_leftBumpOneShortTwo n)
        (aux_leftBumpOne_short_one_nonneg n) (aux_leftBumpOne_short_two_nonneg n) k
    calc
      ∑ ell ∈ κ,
        (finiteVariationSeminorm
          (fun s : aux_dyadicInterval ell ↦
            aux_leftBumpOne_averageLp hn (phiFourSchwartz b k) f (s : ℝ)) 2 J) ^ (2 : ℝ) =
          ∑ ell ∈ κ,
            (finiteVariationSeminorm
              (fun s : aux_dyadicInterval ell ↦
                aux_leftBumpOne_averageLp hn phi f (s : ℝ)) 2 J) ^ (2 : ℝ) := by
            congr 3
      _ ≤ 8 * X ^ ((2 : ℝ)⁻¹) * Y ^ ((2 : ℝ)⁻¹) := hlocal
      _ ≤ 16 * w2 * ENNReal.ofReal (C_leftBumpOneShortOne n) ^ ((2 : ℝ)⁻¹) *
          ENNReal.ofReal (C_leftBumpOneShortTwo n) ^ ((2 : ℝ)⁻¹) * P := hweighted
      _ = 16 * ENNReal.ofReal
          (Real.sqrt (C_leftBumpOneShortOne n) *
            Real.sqrt (C_leftBumpOneShortTwo n) * Real.rpow 2 ((k : ℝ) / 2)) * P := by
          rw [show 16 * w2 * ENNReal.ofReal (C_leftBumpOneShortOne n) ^ ((2 : ℝ)⁻¹) *
              ENNReal.ofReal (C_leftBumpOneShortTwo n) ^ ((2 : ℝ)⁻¹) * P =
              16 * (w2 * ENNReal.ofReal (C_leftBumpOneShortOne n) ^ ((2 : ℝ)⁻¹) *
                ENNReal.ofReal (C_leftBumpOneShortTwo n) ^ ((2 : ℝ)⁻¹)) * P by ring,
            hconstants]
      _ = 16 * ENNReal.ofReal
          (Real.sqrt (C_leftBumpOneShortOne n) *
            Real.sqrt (C_leftBumpOneShortTwo n) * Real.rpow 2 ((k : ℝ) / 2)) *
          ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by rfl
  · have hempty : κ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hκ
    simp [hempty]
end Auto
