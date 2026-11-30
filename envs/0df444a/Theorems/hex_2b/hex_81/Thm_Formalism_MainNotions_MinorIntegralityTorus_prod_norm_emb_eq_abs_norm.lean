-- Prove2me | Theorems.hex_2b.hex_81.Thm_Formalism_MainNotions_MinorIntegralityTorus_prod_norm_emb_eq_abs_norm
-- name    : Formalism.MainNotions.MinorIntegralityTorus.prod_norm_emb_eq_abs_norm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:39:48.016192+00:00
-- url     : https://prove2.me/theorems/2b810b62-9d69-5c4e-9c9c-3b8ff734ac14
-- title:
--   Minor Integrality Torus: prod norm emb eq abs norm
-- statement:
--   The Minor Integrality Torus construction uses the prod norm emb eq abs norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/MinorIntegralityTorus.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/MinorIntegralityTorus.lean#L11-L18

import Definitions.hex_07.hex_3e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KTwoMinorIntegrality
import Definitions.hex_45.hex_48.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MinorIntegralityTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.MinorIntegralityTorus
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt

theorem Formalism.MainNotions.MinorIntegralityTorus.prod_norm_emb_eq_abs_norm {K : Type*} [Field K] [NumberField K] (x : K) :
    ∏ σ : K →+* ℂ, ‖σ x‖ = |((Algebra.norm ℚ x : ℚ) : ℝ)| := by sorry
