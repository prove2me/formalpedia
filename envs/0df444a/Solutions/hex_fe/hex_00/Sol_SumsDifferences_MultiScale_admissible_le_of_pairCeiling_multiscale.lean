-- Prove2me | solution 1 for SumsDifferences.MultiScale.admissible_le_of_pairCeiling_multiscale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:45:35.047541+00:00
-- url     : https://prove2.me/submissions/40be20be-f010-4100-ac3d-debf83ed1113

module
public import Mathlib
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Theorems.hex_c5.hex_34.Thm_SumsDifferences_MultiScale_admissible_le_of_pairCeiling_multiscale_J

set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.MultiScale
namespace SumsDifferences.MultiScale
theorem _root_.solution {θ lam C : ℝ} (hlam : 1 ≤ lam) (hC : 0 < C)
    (hpair : ∀ X Y : Finset ℤ, (#(X - Y) : ℝ) ≤ C * (#(X + Y) : ℝ) ^ lam)
    (h : Admissible θ) : θ ≤ 2 - 1 / lam := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨J, hJ⟩ := exists_nat_gt (1 / (θ - (2 - 1 / lam)))
  have hpos : 0 < θ - (2 - 1 / lam) := by linarith
  have hJ1 : 1 ≤ J := by
    have : (0 : ℝ) < J := lt_trans (by positivity) hJ
    exact_mod_cast this
  have hb := admissible_le_of_pairCeiling_multiscale_J hlam hC hpair h hJ1
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
  have : 1 / (J : ℝ) < θ - (2 - 1 / lam) := by
    rw [div_lt_iff₀ hJ0]
    rw [div_lt_iff₀ hpos] at hJ
    linarith
  linarith
end SumsDifferences.MultiScale
