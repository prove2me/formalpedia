-- Prove2me | Theorems.hex_43.hex_21.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_lift_unique__22ff9f98e5f8
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_lift_unique__22ff9f98e5f8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:55:38.940999+00:00
-- url     : https://prove2.me/theorems/43219cb8-5f50-5511-8648-531371a9df9d
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Geom S3 lift unique  22ff9f98e5f8: P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Geom S3 lift unique  22ff9f98e5f8
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Geom S3 lift unique  22ff9f98e5f8 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Geom S3 lift unique  22ff9f98e5f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GeometryEquivarianceEmbedding.lean#L31-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GeometryEquivarianceEmbedding.lean#L31-L46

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

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_lift_unique__22ff9f98e5f8 {z z' : Fin (2 * r + k + 1) → ℂ} {y : B.Mat k r} (hd : (Zhat k r z z' y).det ≠ 0)
    {x : Fin (2 * r + k + 1) → ℂ} (hx : x ∈ Fsp k r z')
    (horth : ∀ a, herm (Hpk k r) (y *ᵥ x) (fvec k r z a) = 0) : x = 0 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«JA».«SSn».«Geom».«S3».«lift_unique'» := P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_lift_unique__22ff9f98e5f8
