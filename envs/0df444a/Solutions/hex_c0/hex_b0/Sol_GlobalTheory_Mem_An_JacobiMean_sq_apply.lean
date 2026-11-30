-- Prove2me | solution 1 for GlobalTheory.Mem.An.JacobiMean.sq_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:10:53.911883+00:00
-- url     : https://prove2.me/submissions/35e605a5-cc51-4900-9b9c-a8d5e1b2dba5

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
theorem _root_.solution {M : ℕ} (χ : DirichletCharacter ℂ M) (h : χ ^ 2 = 1) {u : ℕ} (hu : Nat.Coprime u M) :
    χ (u : ZMod M) ^ 2 = 1 := by
  have h1 : (χ ^ 2) (u : ZMod M) = 1 := by
    rw [h]; exact MulChar.one_apply ((ZMod.isUnit_iff_coprime u M).2 hu)
  rwa [MulChar.pow_apply' χ (by norm_num)] at h1
end GlobalTheory.Mem.An.JacobiMean
