-- Prove2me | Theorems.hex_38.hex_72.Thm_Formalism_FourierDecayAlt_P_S3x7_mk_up
-- name    : Formalism.FourierDecayAlt.P.S3x7.mk_up
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T22:09:50.075824+00:00
-- url     : https://prove2.me/theorems/38722746-587c-4e05-a24d-5ebd57574bdf
-- title:
--   S3x7: mk up
-- statement:
--   The S3x7 construction uses the mk up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LduDecompositionExists.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LduDecompositionExists.lean#L44-L46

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

theorem Formalism.FourierDecayAlt.P.S3x7.mk_up {r : ℕ} {U : Matrix (Fin r) (Fin r) A} (h : ∀ i j, j < i → U i j = 0)
    (h1 : ∀ i, U i i = 1) : IsUpUni U := by sorry
