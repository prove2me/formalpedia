-- Prove2me | solution 1 for GlobalTheory.Mem.An.rpow_lt_of_mem_PP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:43:47.993424+00:00
-- url     : https://prove2.me/submissions/0561c612-f560-46cd-9221-52282b190bb9

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_df.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__PageThm_f2e9c9300440fc89
import Definitions.hex_ef.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JacobiSymEqOfModEqFourMul
import Definitions.hex_9b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InPartMulOutPartMulSq
import Definitions.hex_76.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeanSqCardPrimeFactorsOutPart
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardPrimesResidueGeRpow
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumVonMangoldtLeTwoMul
import Definitions.hex_6c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SquarefreePrimeSumExceptionalStatement
import Definitions.hex_39.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicativeWeightPrimeSum
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An
open Formalism.HermitianLattices.GL2PrimeSums Formalism.HermitianLattices.GL2a2
namespace GlobalTheory.Mem.An
theorem _root_.solution {x X : ℝ} {m₀ a₀ q : ℕ} (hx : Real.exp 1600 ≤ x) (h8 : 8 ≤ m₀) (hX : 0 < X)
    (h1 : (1 / 4) * Real.log x ^ 2 * Real.log m₀ ≤ Real.log X) (hq : q ∈ PP m₀ a₀ X) :
    x ^ (400 : ℝ) < q := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL : 1600 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hx
  have hm : 2 ≤ Real.log m₀ := by
    have h2 : Real.log 8 ≤ Real.log m₀ := Real.log_le_log (by norm_num) (by exact_mod_cast h8)
    have h3 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  have hq1 : Real.sqrt X < q := by
    have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hq).1).1
    exact (Nat.floor_lt (Real.sqrt_nonneg X)).1 this
  refine lt_of_le_of_lt ?_ hq1
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hx0 _) (Real.sqrt_pos.2 hX), Real.log_rpow hx0,
    Real.log_sqrt hX.le]
  have h4 : Real.log x ^ 2 * 2 ≤ Real.log x ^ 2 * Real.log m₀ :=
    mul_le_mul_of_nonneg_left hm (sq_nonneg _)
  nlinarith
end GlobalTheory.Mem.An
