-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.Gm.stabU_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:05:45.709216+00:00
-- url     : https://prove2.me/submissions/df6d0cd3-7988-4860-a4ed-fd028880a7e0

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
import Theorems.hex_aa.hex_8b.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_of_toM
import Theorems.hex_79.hex_1a.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_gTC_eq
import Theorems.hex_e7.hex_8d.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_conjB
import Theorems.hex_98.hex_f9.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_isUpUni_iff
import Theorems.hex_ed.hex_27.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_isLoUni_iff
import Theorems.hex_3f.hex_d5.Thm_Formalism_FourierDecayAlt_P_G4_lowerUni_blk_iff
import Theorems.hex_99.hex_e1.Thm_Formalism_FourierDecayAlt_P_G4_lowerUni_conj
import Theorems.hex_0e.hex_25.Thm_Formalism_FourierDecayAlt_P_G4_upperUni_blk_iff
import Theorems.hex_89.hex_06.Thm_Formalism_FourierDecayAlt_P_G4_upperUni_inv
import Theorems.hex_99.hex_82.Thm_Formalism_FourierDecayAlt_P_G4_upperUni_upper
import Theorems.hex_3a.hex_9a.Thm_Formalism_FourierDecayAlt_P_G4_upper_coordU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InterlacingSignCuts Formalism.MainNotions.InterlacingSignCuts.Gm
open Formalism.MainNotions.S Formalism.MainNotions.S.UnitaryLevelOperators Formalism.FourierDecayAlt.G Formalism.FourierDecayAlt.P
namespace Formalism.MainNotions.InterlacingSignCuts.Gm
theorem _root_.solution (n : ℕ) (t c : ℂ) (ht : t ≠ 0) (hc : c ≠ 0) (k : Matrix (Fin n) (Fin n) ℂ) (hk : IsUpperUni k) :
    blk k 0 0 1 ∈ stabU (gTC (n + 1) t c) := by
  refine ⟨(isUpUni_iff _).2 ((G4.upperUni_blk_iff _ _ _ _).2 ⟨hk, rfl, rfl⟩), (isLoUni_iff _).2 ?_⟩
  rw [gTC_eq, of_toM, ← G4.upper_coordU hk, conjB n t c ht hc, G4.lowerUni_blk_iff]
  exact ⟨G4.lowerUni_conj (G4.upperUni_inv (G4.upperUni_upper _)), rfl, rfl⟩
end Formalism.MainNotions.InterlacingSignCuts.Gm
