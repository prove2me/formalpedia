-- Prove2me | Theorems.hex_1a.hex_93.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_omW__N_c772bc64641a
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_omW__N_c772bc64641a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:06:15.254659+00:00
-- url     : https://prove2.me/theorems/1a9336d9-a6c3-5781-ae67-6b8dadcd9d52
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Geom S3 om W  N c772bc64641a: P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Geom S3 om W  N c772bc64641a
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Geom S3 om W  N c772bc64641a construction uses the P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Geom S3 om W  N c772bc64641a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GeometryEquivarianceEmbedding.lean#L217-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GeometryEquivarianceEmbedding.lean#L217-L225

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_7a.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GeometryEquivarianceEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.AdmissibleLieWords
open PI.UnitaryGroupMassFormula.GsFr PI.UnitaryGroupMassFormula.DLm.Gram
open Matrix
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S3
variable {k r : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_omW__N_c772bc64641a {z z' : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (hz' : C2.StdZ k r z') {n n' : B.Mat k r}
    (hn : n ∈ Nset k r) (hn' : n' ∈ Nset k r) {y : B.Mat k r} (hy : y ∈ B.GV k r) :
    omW' k r z z' (n * y * n') = omW' k r z z' y := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«JA».«SSn».«Geom».«S3».«omW'_N» := P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_omW__N_c772bc64641a
