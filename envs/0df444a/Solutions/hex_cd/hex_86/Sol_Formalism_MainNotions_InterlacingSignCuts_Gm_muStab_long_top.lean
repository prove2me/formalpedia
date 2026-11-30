-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.Gm.muStab_long_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:42:25.37815+00:00
-- url     : https://prove2.me/submissions/6e0176bf-b17c-4e44-91a2-1f541c468ecd

import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_e1.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HereditaryPositivity
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_18.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BoxOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_a7.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChebyshevExtremalPolynomials
import Definitions.hex_f3.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FacSuccOfNotMem
import Definitions.hex_cf.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdditiveCharacterPsi
import Definitions.hex_6e.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AffineChangeOfVariables
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_dc.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Markov
import Definitions.hex_50.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneLevelInequality
import Definitions.hex_4d.hex_e4.Def_Formalism_LatticeTheta_ThetaShiftInversion
import Mathlib
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c7.hex_4e.Def_Formalism_LatticeRigidity_RecursionUnrestrictedFalse
import Definitions.hex_bd.hex_7a.Def_Formalism_HermitianCurvature_StatementTA
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Theorems.hex_e3.hex_1b.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_lieE_nontrivial
import Theorems.hex_62.hex_96.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_continuous_unrealify
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InterlacingSignCuts Formalism.MainNotions.InterlacingSignCuts.Gm
open Formalism.MainNotions.S.UnitaryLevelOperators Formalism.FourierDecayAlt.G Formalism.FourierDecayAlt.P Formalism.MainNotions.S
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace Formalism.MainNotions.InterlacingSignCuts.Gm
theorem _root_.solution (n : ℕ) (c z : ℂ) (hc : c ≠ 0) (hz : z ≠ 0) : muStab c (gZW (n + 2) z) Set.univ = ⊤ := by
  haveI := lieE_nontrivial n z hz
  unfold muStab
  have hm : Measurable (fun x : lieE (stabU (gZW (n + 2) z)) =>
      (fun i j => NormedSpace.exp (unrealify ((x : lieE (stabU (gZW (n + 2) z))) :
        EuclideanSpace ℝ (Fin (n + 2) × Fin (n + 2) × Bool))) i j : Msq (n + 2))) := by
    refine Continuous.measurable ?_
    have h1 : Continuous fun x : lieE (stabU (gZW (n + 2) z)) =>
        NormedSpace.exp (unrealify ((x : lieE (stabU (gZW (n + 2) z))) :
          EuclideanSpace ℝ (Fin (n + 2) × Fin (n + 2) × Bool))) :=
      NormedSpace.exp_continuous.comp ((continuous_unrealify _).comp continuous_subtype_val)
    exact h1
  rw [Measure.smul_apply, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]
  haveI : NoncompactSpace (lieE (stabU (gZW (n + 2) z))) := NormedSpace.noncompactSpace ℝ _
  rw [measure_univ_of_isAddLeftInvariant, smul_eq_mul, ENNReal.mul_top]
  unfold sdScale
  have : 0 < ‖c‖ / (2 * Real.pi) := div_pos (norm_pos_iff.2 hc) (by positivity)
  exact (ENNReal.ofReal_pos.2 (pow_pos this _)).ne'
end Formalism.MainNotions.InterlacingSignCuts.Gm
