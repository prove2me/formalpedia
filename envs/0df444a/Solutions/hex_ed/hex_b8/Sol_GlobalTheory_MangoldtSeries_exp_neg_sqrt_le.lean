-- Prove2me | solution 1 for GlobalTheory.MangoldtSeries.exp_neg_sqrt_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:37:33.62513+00:00
-- url     : https://prove2.me/submissions/d172a1ad-eaa2-48c3-a1b4-caef962c7953

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_14.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplZeta_63546cc11c238c13
import Definitions.hex_3d.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplChi_835b5c3e5944dd1c
import Definitions.hex_51.hex_30.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LogDerOne_a1ce1da79bfc3842
import Definitions.hex_5d.hex_26.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ZeroCount_7adbd364936f9fe0
import Definitions.hex_56.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Psi0ZeroFreeRegionBoundStatement
import Definitions.hex_22.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogDerivSeriesOfExplicit
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.MangoldtSeries
namespace GlobalTheory.MangoldtSeries
theorem _root_.solution (c L : ℝ) (hc : 0 < c) (hL : 0 < L) :
    Real.exp (-c * Real.sqrt L) ≤ 24 / c ^ 4 / L ^ 2 := by
  have hy : 0 ≤ c * Real.sqrt L := by positivity
  have h4 := Real.pow_div_factorial_le_exp (c * Real.sqrt L) hy 4
  have hs : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
  have hpow : (c * Real.sqrt L) ^ 4 = c ^ 4 * L ^ 2 := by
    rw [mul_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul (Real.sqrt L), hs]
  have hE : c ^ 4 * L ^ 2 / 24 ≤ Real.exp (c * Real.sqrt L) := by
    calc c ^ 4 * L ^ 2 / 24 = (c * Real.sqrt L) ^ 4 / ((4 : ℕ).factorial : ℝ) := by
          rw [hpow]; norm_num [Nat.factorial]
      _ ≤ _ := h4
  rw [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  calc (24 / c ^ 4 / L ^ 2)⁻¹ = c ^ 4 * L ^ 2 / 24 := by field_simp
    _ ≤ _ := hE
end GlobalTheory.MangoldtSeries
