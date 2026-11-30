-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.Mod.ident
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:25:39.969852+00:00
-- url     : https://prove2.me/submissions/a588a87b-ea0b-46d3-a601-60bf3859e11a

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
  Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ}
open Formalism.MainNotions.Lnk.Mod
variable (M : Mod Fm x) (hx : Fm.x1 < x)
variable (N : ℕ) (CH etaB eB : ℝ) (ηv ev : M.e.A → ℝ)
namespace Formalism.MainNotions.Lnk.Mod
theorem _root_.solution (ell : AddChar (E0 × M.e.A) ℂ → ℂ) (hl : (Fm.L x M.i0).logDerivativeAtOne = (ell chC).re) :
    Ident (M.data N CH etaB eB ηv ev) M.AD N ell M.TT M.a M.w M.eT M.eP :=
  ⟨fun τ => by
      show (M.av τ.1 : ℝ) = (M.av (hval M.e (hOfNat M.e τ.1)) : ℝ)
      rw [hval_hOfNat _ _ (TTn_lt Fm x M.i0 τ.2)],
    fun _ _ _ => rfl, rfl, hl, fun _ => rfl⟩
end Formalism.MainNotions.Lnk.Mod
