-- Prove2me | solution 1 for GlobalTheory.Mem.An.JacobiMean.eventually_sizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:01:51.411816+00:00
-- url     : https://prove2.me/submissions/1366fa77-2701-4bdd-b0d1-e62e411348ca

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_df.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__PageThm_f2e9c9300440fc89
import Definitions.hex_8e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsJacobiSymEqNegOne
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardPrimesResidueGeRpow
import Definitions.hex_ba.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SquarefreePrimeSumExceptional

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An GlobalTheory.Mem.An.JacobiMean
open Formalism.HermitianLattices.GL2PrimeSums (Li Emain PP)
namespace GlobalTheory.Mem.An.JacobiMean
theorem _root_.solution {a K c κ B : ℝ} (ha : 0 < a) (hK : 0 < K) (hc : 0 < c) (hκ : 0 < κ) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 1 ≤ Real.log x ∧ B ≤ Real.log x ∧ K * Real.log x ^ 4 ≤ x ^ a ∧
      Real.exp (-c * Real.log x ^ 2) ≤ κ := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) ha).bound (inv_pos.2 hK)
  have h2 : Tendsto (fun x : ℝ => Real.exp (-c * Real.log x ^ 2)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    exact ((tendsto_pow_atTop (by norm_num)).comp Real.tendsto_log_atTop).const_mul_atTop_of_neg (by linarith)
  filter_upwards [h1, h2.eventually (eventually_le_nhds hκ), eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop B] with x k1 k2 k3 k4 k5
  refine ⟨k3, k4, k5, ?_, k2⟩
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at k1
  rwa [← le_inv_mul_iff₀ hK]
end GlobalTheory.Mem.An.JacobiMean
