-- Prove2me | Theorems.hex_27.hex_10.Thm_Formalism_L2_DIV_subspace_rank_at_of_family
-- name    : Formalism.L2.DIV.subspace_rank_at_of_family
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T14:15:17.181634+00:00
-- url     : https://prove2.me/theorems/27102c65-0b64-5714-b6c6-6b72b0cacfac
-- title:
--   DIV: subspace rank at of family
-- statement:
--   The DIV construction uses the subspace rank at of family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/LinkDefN.lean#L74-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/LinkDefN.lean#L74-L75

import Mathlib
import Definitions.hex_ba.hex_29.Def_Formalism_LocalToGlobal_Divisibility_LinkDef
import Definitions.hex_71.hex_c2.Def_Formalism_AdicCompletionExports_NonnegativeDivisors_Imports
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_c2.hex_30.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAct
import Definitions.hex_1f.hex_a1.Def_Formalism_LocalToGlobal_Divisibility_LinkDefN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.BasicNotions Formalism.MainNotions Formalism.AdicCompletionExports.NonnegativeDivisors

theorem Formalism.L2.DIV.subspace_rank_at_of_family {eps : ℝ} (Fm : FamP eps) (h : SmallLevelRankEq Fm) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, SubspaceRankAt (Fm.L x i) := by sorry
