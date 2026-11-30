-- Prove2me | Theorems.hex_3c.hex_b3.Thm_Formalism_L2_NR_one_sub_C_mul_X
-- name    : Formalism.L2.NR.one_sub_C_mul_X
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:22:20.260134+00:00
-- url     : https://prove2.me/theorems/3cb3b883-ec00-59d7-9901-129702b290dc
-- title:
--   NR: one sub C mul X
-- statement:
--   The NR construction uses the one sub C mul X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/ValLeOneOfIsIntegral.lean#L85-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/ValLeOneOfIsIntegral.lean#L85-L87

import Definitions.hex_e8.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RhoDefs
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_d5.hex_87.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ValLeOneOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual NumberField IsDedekindDomain Polynomial
open scoped Pointwise
open Formalism Formalism.L2 Formalism.L2.NR
variable {K : Type} [Field K]

theorem Formalism.L2.NR.one_sub_C_mul_X (μ : K) (h : μ ≠ 0) : (1 - C μ * X : K[X]) = C (-μ) * (X - C μ⁻¹) := by sorry
