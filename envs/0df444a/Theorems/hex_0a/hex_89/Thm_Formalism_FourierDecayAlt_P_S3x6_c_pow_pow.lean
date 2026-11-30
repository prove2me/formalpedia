-- Prove2me | Theorems.hex_0a.hex_89.Thm_Formalism_FourierDecayAlt_P_S3x6_c_pow_pow
-- name    : Formalism.FourierDecayAlt.P.S3x6.c_pow_pow
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:00:45.147135+00:00
-- url     : https://prove2.me/theorems/0a894f8f-e828-4770-ae0c-7175d4839ab6
-- title:
--   S3x6: c pow pow
-- statement:
--   The S3x6 construction uses the c pow pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RestrictOrthogonalComplementNondeg.lean#L519-L520
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RestrictOrthogonalComplementNondeg.lean#L519-L520

import Definitions.hex_df.hex_73.Def_Formalism_HermitianCurvature_MemParahoricTimesPrincipalCongruenceIff
import Definitions.hex_43.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictOrthogonalComplementNondeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3x6
open Module
variable {K : Type} [Field K] {σ : K →+* K}
open Finset
variable (K : Type) [Field K] [Fintype K] (q : ℕ)

theorem Formalism.FourierDecayAlt.P.S3x6.c_pow_pow (hq : Fintype.card K = q ^ 2) (x : K) : (x ^ q) ^ q = x := by sorry
