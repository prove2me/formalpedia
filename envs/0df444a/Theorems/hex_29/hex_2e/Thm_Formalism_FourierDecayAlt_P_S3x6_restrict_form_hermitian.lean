-- Prove2me | Theorems.hex_29.hex_2e.Thm_Formalism_FourierDecayAlt_P_S3x6_restrict_form_hermitian
-- name    : Formalism.FourierDecayAlt.P.S3x6.restrict_form_hermitian
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:24:00.102469+00:00
-- url     : https://prove2.me/theorems/292e7a11-cfa5-4a60-a9f9-c2d056e7ee29
-- title:
--   S3x6: restrict form hermitian
-- statement:
--   The S3x6 construction uses the restrict form hermitian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RestrictOrthogonalComplementNondeg.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RestrictOrthogonalComplementNondeg.lean#L31-L32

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
variable {V : Type} [AddCommGroup V] [Module K V]

theorem Formalism.FourierDecayAlt.P.S3x6.restrict_form_hermitian {h : V →ₛₗ[σ] V →ₗ[K] K} (hh : Herm h) (W : Submodule K V) :
    Herm (restrictFormAlt h W) := by sorry
