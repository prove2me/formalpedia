-- Prove2me | Theorems.hex_41.hex_07.Thm_Formalism_FourierDecayAlt_P_S3x8_range_stable
-- name    : Formalism.FourierDecayAlt.P.S3x8.range_stable
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T21:15:45.350462+00:00
-- url     : https://prove2.me/theorems/4107a68b-bb84-4e60-979f-b077b12d1124
-- title:
--   S3x8: range stable
-- statement:
--   The S3x8 construction uses the range stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CentreBlockStructure.lean#L260-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CentreBlockStructure.lean#L260-L263

import Definitions.hex_df.hex_73.Def_Formalism_HermitianCurvature_MemParahoricTimesPrincipalCongruenceIff
import Definitions.hex_3a.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CentreBlockStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3x8
open Matrix Finset
open Formalism.DoubleCosetMeasures (IsUpUni IsLowUni isUpUni_mul isUpUni_inv isUpUni_one isUpUni_det isLowUni_det)
open Formalism.FourierDecayAlt.S3
variable {o : Type} [CommRing o] {k0 : Type} [Field k0] [Algebra o k0]

theorem Formalism.FourierDecayAlt.P.S3x8.range_stable (a : o) (x : k0) (hx : x ∈ (algebraMap o k0).toAddMonoidHom.range) :
    algebraMap o k0 a * x ∈ (algebraMap o k0).toAddMonoidHom.range := by sorry
