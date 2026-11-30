-- Prove2me | solution 1 for PositivityTheory.HtPt.Pflag.aeval_neg_hsymm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:40:04.038725+00:00
-- url     : https://prove2.me/submissions/600bdb67-1c86-4610-99be-9264f639c7b4

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_98.hex_8d.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_TrivFlagKills
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_b0.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHsymmShift
import Definitions.hex_bb.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwistedDualGensExist
import Definitions.hex_5b.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSymmetricSpanHsymm
import Definitions.hex_b4.hex_51.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NumericalSegreClosed
import Definitions.hex_8b.hex_7b.Def_Development_WeilBound_CoreStatements_IdealCycleValues_ProjIdealIndependentOfBasis
import Definitions.hex_d4.hex_3b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PflagZ
import Definitions.hex_b4.hex_2b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PflagInd
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Pflag
namespace PositivityTheory.HtPt.Pflag
theorem _root_.solution (N a : ℕ) :
    aeval (fun i => (-X i : MvPolynomial (Fin N) ℝ)) (hsymm (Fin N) ℝ a) =
      C ((-1 : ℝ) ^ a) * hsymm (Fin N) ℝ a := by
  have hneg : (fun i : Fin N => (-X i : MvPolynomial (Fin N) ℝ)) = fun i => C (-1) * X i := by
    funext i
    simp
  simp only [hsymm, map_sum, map_multiset_prod, Multiset.map_map, Function.comp_def, aeval_X,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hneg, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, ← map_pow]
  simp
end PositivityTheory.HtPt.Pflag
