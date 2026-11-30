-- Prove2me | Theorems.hex_1a.hex_ea.Thm_Formalism_FourierDecayAlt_P_S3x7_border_mul
-- name    : Formalism.FourierDecayAlt.P.S3x7.border_mul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T21:11:45.428678+00:00
-- url     : https://prove2.me/theorems/1aead74a-cdb0-473e-ade8-dff8e6e88e75
-- title:
--   S3x7: border mul
-- statement:
--   The S3x7 construction uses the border mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LduDecompositionExists.lean#L209-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LduDecompositionExists.lean#L209-L216

import Definitions.hex_df.hex_73.Def_Formalism_HermitianCurvature_MemParahoricTimesPrincipalCongruenceIff
import Definitions.hex_7e.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LduDecompositionExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3x7
open Matrix Finset
open Formalism.DoubleCosetMeasures (IsUpUni IsLowUni isUpUni_mul isLowUni_mul isUpUni_inv isLowUni_inv isUpUni_one isLowUni_one
  isUpUni_det isLowUni_det)
open Formalism.FourierDecayAlt.S3
variable {A : Type} [CommRing A]

theorem Formalism.FourierDecayAlt.P.S3x7.border_mul {r : ℕ} (B B' : Matrix (Fin r) (Fin r) A) (v u v' u' : Fin r → A) (c c' : A) :
    border B v u c * border B' v' u' c' =
      border (B * B' + Matrix.vecMulVec v u') (B *ᵥ v' + c' • v) (u ᵥ* B' + c • u')
        (u ⬝ᵥ v' + c * c') := by sorry
