-- Prove2me | Theorems.hex_38.hex_24.Thm_P2M_Formalism_FourierDecayAlt_P_HaarMassHermitianCurvature_normS__W__univ_eq_one_a26283840df5
-- name    : P2M_Formalism_FourierDecayAlt_P_HaarMassHermitianCurvature_normS__W__univ_eq_one_a26283840df5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:05:03.769719+00:00
-- url     : https://prove2.me/theorems/3824a821-31f9-5dbc-928e-edb7c613659b
-- title:
--   P2 M Formalism Fourier Decay Alt P Haar Mass Hermitian Curvature norm S  W  univ eq one a26283840df5: P2 M Formalism Fourier Decay Alt P Haar Mass Hermitian Curvature norm S  W  univ eq one a26283840d
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Haar Mass Hermitian Curvature norm S  W  univ eq one a26283840df5 construction uses the P2 M Formalism Fourier Decay Alt P Haar Mass Hermitian Curvature norm S  W  univ eq one a26283840df5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExistsPlaceWithVectors.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExistsPlaceWithVectors.lean#L63-L65

import Definitions.hex_57.hex_64.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevTransportHer
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_cf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RankOneEmbeddings
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_d9.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TLFinal
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_30.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsPlaceWithVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.HaarMassHermitianCurvature
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem P2M_Formalism_FourierDecayAlt_P_HaarMassHermitianCurvature_normS__W__univ_eq_one_a26283840df5 (Bs : B.RealPlaceData k r Wp Wq) : (normS Bs).μW' Set.univ = 1 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«HaarMassHermitianCurvature».«normS_μW'_univ_eq_one» := P2M_Formalism_FourierDecayAlt_P_HaarMassHermitianCurvature_normS__W__univ_eq_one_a26283840df5
