-- Prove2me | Theorems.hex_1d.hex_b5.Thm_Formalism_MainNotions_Gaps_CC_Fib_Gam_eq_bot_iff
-- name    : Formalism.MainNotions.Gaps.CC.Fib.Gam_eq_bot_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:07:12.170151+00:00
-- url     : https://prove2.me/theorems/1db50c10-514d-510e-bb4c-102d519c44ac
-- title:
--   Fib: Gam eq bot iff
-- statement:
--   The Fib construction uses the Gam eq bot iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountFib.lean#L231-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountFib.lean#L231-L233

import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_eb.hex_f5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountFib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Fib
open MulAction
variable {G : Type*} [Group G]

theorem Formalism.MainNotions.Gaps.CC.Fib.Gam_eq_bot_iff {Γ U : Subgroup G} {x : G} :
    Gam Γ U x = ⊥ ↔ ∀ γ ∈ Γ, x⁻¹ * γ * x ∈ U → γ = 1 := by sorry
