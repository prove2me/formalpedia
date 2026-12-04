-- Prove2me | Theorems.hex_01.hex_ec.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S5_lift_X__9cd39f290788
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S5_lift_X__9cd39f290788
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:04:57.313593+00:00
-- url     : https://prove2.me/theorems/01ec9da4-b056-5637-b0e5-60a452540676
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Geom S5 lift X  9cd39f290788: P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Geom S5 lift X  9cd39f290788
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Geom S5 lift X  9cd39f290788 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Geom S5 lift X  9cd39f290788 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbeddingMulVecFactorization.lean#L100-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbeddingMulVecFactorization.lean#L100-L117

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_9a.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddingMulVecFactorization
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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S5
variable {k r : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S5_lift_X__9cd39f290788 {z z' : Fin (2 * r + k + 1) → ℂ} {y : B.Mat k r} (hy : y ∈ B.GV k r)
    {u : Fin (2 * r + k + 1) → ℂ} (huW : u ∈ Wsp k r z') (huo : herm (Hpk k r) u (omW' k r z z' y) = 0) :
    Lm k r z z' y *ᵥ u - u ∈ Xsp k r := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«JA».«SSn».«Geom».«S5».«lift_X'» := P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S5_lift_X__9cd39f290788
