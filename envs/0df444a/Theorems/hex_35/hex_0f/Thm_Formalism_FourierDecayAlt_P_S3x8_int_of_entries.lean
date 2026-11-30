-- Prove2me | Theorems.hex_35.hex_0f.Thm_Formalism_FourierDecayAlt_P_S3x8_int_of_entries
-- name    : Formalism.FourierDecayAlt.P.S3x8.int_of_entries
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T21:15:04.989161+00:00
-- url     : https://prove2.me/theorems/350f7295-f3a9-4421-8248-61b930c64baf
-- title:
--   S3x8: int of entries
-- statement:
--   The S3x8 construction uses the int of entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CentreBlockStructure.lean#L250-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CentreBlockStructure.lean#L250-L253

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

theorem Formalism.FourierDecayAlt.P.S3x8.int_of_entries {m n : Type} {x : Matrix m n k0}
    (h : ∀ a b, x a b ∈ (algebraMap o k0).toAddMonoidHom.range) : Integral o x := by sorry
