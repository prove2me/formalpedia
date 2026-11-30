-- Prove2me | solution 1 for OAI.Problem313.low_degree_influence_bound
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T02:05:13.873924+00:00
-- url     : https://prove2.me/submissions/388edf55-e0e6-47df-a663-4d005c102f49

import Mathlib
import Definitions.hex_ac.hex_bd.Def_SharpThreshold
import Definitions.hex_ca.hex_48.Def_OAI_Combinatorics_SharpThreshold_Model
import Definitions.hex_08.hex_71.Def_OAI_Combinatorics_SharpThreshold_BlockOrbit
import Definitions.hex_8c.hex_7f.Def_OAI_Combinatorics_SharpThreshold_FourierBasis
import Definitions.hex_bc.hex_22.Def_OAI_Combinatorics_SharpThreshold_FourierOrthogonality
import Definitions.hex_b4.hex_c2.Def_OAI_Combinatorics_SharpThreshold_FourierOption
import Definitions.hex_71.hex_14.Def_OAI_Combinatorics_SharpThreshold_SupportDegree
import Definitions.hex_24.hex_61.Def_OAI_Combinatorics_SharpThreshold_BlockCounting
import Definitions.hex_35.hex_8d.Def_OAI_Combinatorics_SharpThreshold_GraphBlockCapture
import Definitions.hex_2e.hex_84.Def_OAI_Combinatorics_SharpThreshold_Permutation
import Definitions.hex_72.hex_de.Def_OAI_Combinatorics_SharpThreshold_InfluenceReindex
import Definitions.hex_72.hex_5e.Def_OAI_Combinatorics_SharpThreshold_BlockRestrictionSymmetry
import Definitions.hex_5e.hex_e9.Def_OAI_Combinatorics_SharpThreshold_BlockSymmetry
import Definitions.hex_7f.hex_d6.Def_OAI_Combinatorics_SharpThreshold_BlockOrbits
import Definitions.hex_bb.hex_29.Def_OAI_Combinatorics_SharpThreshold_Probability
import Definitions.hex_bc.hex_b0.Def_OAI_Combinatorics_SharpThreshold_FourierVariance
import Definitions.hex_df.hex_d9.Def_OAI_Combinatorics_SharpThreshold_RussoReindex
import Definitions.hex_fa.hex_93.Def_OAI_Combinatorics_SharpThreshold_FourierDerivative
import Definitions.hex_c6.hex_06.Def_OAI_Combinatorics_SharpThreshold_BooleanDerivative
import Definitions.hex_2f.hex_91.Def_OAI_Combinatorics_SharpThreshold_RestrictionInfluence
import Definitions.hex_90.hex_c8.Def_OAI_Combinatorics_SharpThreshold_RestrictionMassSubtype

open OAI OAI.Problem313
universe u


theorem solution {ι : Type u} [Fintype ι]
    (a : ι → ℝ) (m I A L : ℝ)
    (hm : 1 ≤ m) (ha : ∀ i, 0 ≤ a i)
    (hsum : ∑ i, a i = I) (hindividual : ∀ i, a i ≤ I/m)
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1)
    (hL1 : L ≤ 1)
    (hprojection : L ≤ A * m ^ (1/16 : ℝ) * ∑ i, (a i) ^ (3/2 : ℝ)) :
    L ≤ m ^ (-1/4 : ℝ) * I := by
  have hm0 : 0 < m := by linarith
  have hI : 0 ≤ I := hsum ▸ Finset.sum_nonneg (fun i _ => ha i)
  have hS : ∑ i, (a i)^(3/2:ℝ) ≤ I * (I/m)^(1/2:ℝ) := by
    have : ∀ i, (a i)^(3/2:ℝ) ≤ a i * (I/m)^(1/2:ℝ) := by
      intro i
      rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add' (ha i) (by norm_num), Real.rpow_one]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ha i) (hindividual i) (by norm_num)) (ha i)
    calc _ ≤ ∑ i, a i * (I/m)^(1/2:ℝ) := Finset.sum_le_sum (fun i _ => this i)
      _ = I * (I/m)^(1/2:ℝ) := by rw [← Finset.sum_mul, hsum]
  by_cases hc : I ≤ m^(3/8:ℝ)
  · have h1 : (I/m)^(1/2:ℝ) ≤ m^(-5/16:ℝ) := by
      calc (I/m)^(1/2:ℝ) ≤ (m^(3/8:ℝ)/m)^(1/2:ℝ) :=
            Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hc hm0.le) (by norm_num)
        _ = m^(-5/16:ℝ) := by rw [← Real.rpow_sub_one hm0.ne', ← Real.rpow_mul hm0.le]; norm_num
    have h2 : m^(1/16:ℝ) * m^(-5/16:ℝ) = m^(-1/4:ℝ) := by rw [← Real.rpow_add hm0]; norm_num
    have hpos1 : 0 ≤ m^(1/16:ℝ) := by positivity
    calc L ≤ A * m^(1/16:ℝ) * ∑ i, (a i)^(3/2:ℝ) := hprojection
      _ ≤ 1 * m^(1/16:ℝ) * (I * m^(-5/16:ℝ)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hA1 hpos1)
            (hS.trans (mul_le_mul_of_nonneg_left h1 hI))
            (Finset.sum_nonneg (fun i _ => by have := ha i; positivity)) (by positivity)
      _ = m^(-1/4:ℝ) * I := by rw [← h2]; ring
  · push_neg at hc
    have h3 : 1 ≤ m^(-1/4:ℝ) * m^(3/8:ℝ) := by
      rw [← Real.rpow_add hm0]; exact Real.one_le_rpow hm (by norm_num)
    have : m^(-1/4:ℝ) * m^(3/8:ℝ) ≤ m^(-1/4:ℝ) * I := mul_le_mul_of_nonneg_left hc.le (by positivity)
    linarith

