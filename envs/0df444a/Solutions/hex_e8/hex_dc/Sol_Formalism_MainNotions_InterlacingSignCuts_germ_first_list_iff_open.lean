-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.germ_first_list_iff_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:47:38.819271+00:00
-- url     : https://prove2.me/submissions/489c310d-9981-401b-a4d2-a2dd37809333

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
import Theorems.hex_be.hex_3f.Thm_Formalism_MainNotions_InterlacingSignCuts_germ_third_clause_of_known
import Theorems.hex_e3.hex_6f.Thm_Formalism_MainNotions_InterlacingSignCuts_germ_fourth_clause_of_known
import Theorems.hex_12.hex_e0.Thm_Formalism_MainNotions_InterlacingSignCuts_germ_ibp_and_theta_log_of_known
import Theorems.hex_74.hex_fa.Thm_Formalism_MainNotions_InterlacingSignCuts_germ_wave_letters_of_known
import Theorems.hex_e0.hex_d1.Thm_Formalism_MainNotions_InterlacingSignCuts_germ_markov_of_middle_bound
import Theorems.hex_d9.hex_73.Thm_Formalism_MainNotions_InterlacingSignCuts_germ_herglotz_of_known
import Theorems.hex_5a.hex_bb.Thm_Formalism_MainNotions_InterlacingSignCuts_germ_poisson_summation_of_known
import Theorems.hex_94.hex_52.Thm_Formalism_MainNotions_InterlacingSignCuts_markov_middle_bound_of_admissible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.InterlacingSignCuts
namespace Formalism.MainNotions.InterlacingSignCuts
theorem _root_.solution (D : Formalism.BasicNotions.D7) (CB Co Cd Cv C1 C2 Cs c C₁ Cg₁ Cg₂ : ℝ) :
    BlockEstimateTheorem.AdmA D CB Co Cd Cv C1 C2 Cs c C₁ Cg₁ Cg₂ ↔ germValuationHypotheses D CB Co Cd Cv C1 C2 Cs c C₁ Cg₁ Cg₂ := by
  constructor
  · rintro ⟨a1, a2, ⟨a3a, a3b, -⟩, ⟨-, a4b⟩, a5, a6, a7, a8, -, ⟨-, a10b⟩, a11, a12, a13, a14, -, -, a17, a18⟩
    exact ⟨a1, a2, ⟨a3a, a3b⟩, a4b, a5, a6, a7, a8, a10b, a11, a12, a13, markov_middle_bound_of_admissible D a14, a17, a18⟩
  · rintro ⟨a1, a2, ⟨a3a, a3b⟩, a4b, a5, a6, a7, a8, a10b, a11, a12, a13, a14, a17, a18⟩
    exact ⟨a1, a2, ⟨a3a, a3b, germ_third_clause_of_known D⟩, ⟨germ_fourth_clause_of_known D, a4b⟩, a5, a6, a7, a8, germ_ibp_and_theta_log_of_known D,
      ⟨germ_wave_letters_of_known D, a10b⟩, a11, a12, a13, germ_markov_of_middle_bound D a14, germ_herglotz_of_known D,
      germ_poisson_summation_of_known D, a17, a18⟩
end Formalism.MainNotions.InterlacingSignCuts
