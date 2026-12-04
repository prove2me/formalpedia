-- Prove2me | solution 1 for GlobalTheory.Diag.PG.Inhab.exists_rankNums
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:57:25.016876+00:00
-- url     : https://prove2.me/submissions/232480ec-1d2c-4bce-8dba-08f815f4d23a

import Mathlib
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGapNonemptyAndRecordNonempty
import Definitions.hex_5a.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOnePrimeElements
import Definitions.hex_dc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRanksRankValFrame
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_de.hex_54.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHostWithPrimesCyclicTwoPower
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_c6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InhabitedAtLargeScale
import Theorems.hex_da.hex_5a.Thm_GlobalTheory_Diag_PG_Inhab_rankNums_of_rankVal
import Theorems.hex_29.hex_09.Thm_GlobalTheory_EX_exists_ranks_cyclic_frame
import Theorems.hex_2e.hex_64.Thm_UpperTheory_Host_cyclic_two_power_frame_facts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
namespace GlobalTheory.Diag.PG.Inhab
theorem _root_.solution (eps CD : ℝ) (h0 : 0 < eps) (h1 : eps < 1 / 52) (hCD : 0 ≤ CD) :
    ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∃ m e k Del : ℕ, Even m ∧ Even k ∧
      RankNums x eps CD m ((2 * 2 ^ e : ℕ) : ℝ) k 1 Del ∧
      ∀ lrd, Real.log 2 ≤ lrd → lrd ≤ x ^ (eps / 2) → RankNums x eps CD m ((2 * 2 ^ e : ℕ) : ℝ) k lrd Del := by
  obtain ⟨x1, h⟩ := rankNums_of_rankVal eps CD h0 h1 hCD
  obtain ⟨x2, hR⟩ := exists_ranks_cyclic_frame eps h0 h1
  refine ⟨max (max x1 x2) 2, fun x hx => ?_⟩
  have hx2 : 2 ≤ x := le_of_max_le_right hx
  let s : Scale := ⟨x, eps, by linarith, h0, h1, 1, le_rfl⟩
  obtain ⟨R, hV, -, hφ⟩ := hR s rfl (le_of_max_le_right (le_of_max_le_left hx))
  obtain ⟨-, -, hn⟩ := h s R rfl (le_of_max_le_left (le_of_max_le_left hx)) hV
  rw [show (R.f : ℝ) = ((2 * 2 ^ R.e : ℕ) : ℝ) by rw [← (UpperTheory.Host.cyclic_two_power_frame_facts hφ).2.2]; rfl] at hn
  refine ⟨R.m, R.e, R.k, delOf x eps CD R, R.m_even, R.k_even, hn 1 ?_ ?_, hn⟩
  · have := Real.log_two_lt_d9; linarith
  · exact Real.one_le_rpow (by show 1 ≤ x; linarith) (by linarith)
end GlobalTheory.Diag.PG.Inhab
