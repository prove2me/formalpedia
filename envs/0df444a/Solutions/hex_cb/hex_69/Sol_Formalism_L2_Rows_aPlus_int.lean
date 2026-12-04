-- Prove2me | solution 1 for Formalism.L2.Rows.aPlus_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:33:39.934812+00:00
-- url     : https://prove2.me/submissions/8750856f-5f5c-43d8-8f11-49a00b484f35

import Definitions.hex_17.hex_45.Def_Formalism_LocalToGlobal_HilbertRowConditions_IsHilbertCF
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_03.hex_a2.Def_Formalism_LocalToGlobal_HilbertRowConditions_KaTiedIffKapDef
import Theorems.hex_f2.hex_53.Thm_Formalism_L2_Rows_getQ_int
import Theorems.hex_3e.hex_e3.Thm_Formalism_L2_Rows_vPar_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Rows
open Formalism.BasicNotions Formalism.L2.Host
namespace Formalism.L2.Rows
theorem _root_.solution (D : D7) (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ D.R.m) (τ : D.what₂.Tau) (i : ℕ) :
    ∃ z : ℤ, aPlus D j τ i = z := by
  obtain ⟨a, ha⟩ := vPar_int D τ i
  obtain ⟨b, hb⟩ := getQ_int _ (D.hc τ).e_int (j - 1)
  obtain ⟨s, hs⟩ := D.R.t_odd
  have hk := D.R.m_add_three_le_k
  have n1 : D.R.nV = D.R.k + D.R.m + 2 * s := by
    show D.R.k + D.R.m - 1 + D.R.t = _
    omega
  have n2 : (D.R.sigW j).1 + 1 = D.R.k + j := by
    show D.R.k + j - 1 + 1 = D.R.k + j
    omega
  have n3 : (D.R.sigW j).2 + j = D.R.m := by
    show D.R.m - j + j = D.R.m
    omega
  have q1 : (D.R.nV : ℚ) = D.R.k + D.R.m + 2 * s := by exact_mod_cast n1
  have q2 : (((D.R.sigW j).1 : ℕ) : ℚ) + 1 = D.R.k + j := by exact_mod_cast n2
  have q3 : (((D.R.sigW j).2 : ℕ) : ℚ) + j = D.R.m := by exact_mod_cast n3
  refine ⟨a + b - ((D.R.k : ℤ) + s - 1 - i + j), ?_⟩
  unfold aPlus
  push_cast
  linear_combination ha + hb + (-1/2 : ℚ) * q1 + (-1/2 : ℚ) * q2 + (1/2 : ℚ) * q3
end Formalism.L2.Rows
