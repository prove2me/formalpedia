-- Prove2me | solution 2 for GlobalTheory.SplitAway.primesOver_rat_eq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T03:26:22.874889+00:00
-- url     : https://prove2.me/submissions/9593ac1a-9a3a-447b-84ce-81c2a67a5db0

import Mathlib
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_b6.hex_65.Def_GroundTheory_GlobalFields_SplittingFromInequality_Galois
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_22.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedThetaIntegralValue
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_39.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPlacewiseSeesawTripleOverHermitianStatement
import Definitions.hex_b5.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaIntegralModerateGrowthOfBoundedKernelStatement
import Definitions.hex_79.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepresentationsForTripleStatement
import Definitions.hex_3a.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_LowVanishFockOfLowVanish
import Definitions.hex_dc.hex_91.Def_Development_AbelianVarietyTheory_Statements_HaarFundamentalDomain_ExistsHaarFundDom
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_c8.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPlaceSplitsCompletelyNotMemEmbedding
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3b.hex_53.Thm_Formalism_SL_Final_primesOver

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
open GlobalTheory GlobalTheory.SplitAway
open GroundTheory.Global Filter
theorem _root_.solution (E : Type) [Field E] [NumberField E] (u : HeightOneSpectrum (𝓞 ℚ)) :
    u.asIdeal.primesOver (𝓞 E) = (u.asIdeal.under ℤ).primesOver (𝓞 E) := by
  have hs : Function.Surjective (algebraMap ℤ (𝓞 ℚ)) := fun x =>
    ⟨Rat.ringOfIntegersEquiv x, by
      rw [algebraMap_int_eq, eq_intCast, ← map_intCast Rat.ringOfIntegersEquiv.symm, Int.cast_id,
        RingEquiv.symm_apply_apply]⟩
  ext P
  simp only [Ideal.primesOver, Set.mem_setOf_eq]
  refine and_congr_right fun _ => ?_
  rw [Ideal.liesOver_iff, Ideal.liesOver_iff]
  constructor
  · intro h; rw [h, Ideal.under_under]
  · intro h
    apply Ideal.comap_injective_of_surjective _ hs
    change u.asIdeal.under ℤ = (P.under (𝓞 ℚ)).under ℤ
    rw [h, Ideal.under_under]
