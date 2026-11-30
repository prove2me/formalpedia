-- Prove2me | Theorems.hex_41.hex_37.Thm_LateralTheory_E_PullMonoPf_PullMono_of
-- name    : LateralTheory.E.PullMonoPf.PullMono_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:51:45.892877+00:00
-- url     : https://prove2.me/theorems/4137a163-98a4-58bf-be72-3f5e60250101
-- title:
--   Pull Mono Pf: Pull Mono of
-- statement:
--   The Pull Mono Pf construction uses the Pull Mono of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PullMonoPf.lean#L112-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PullMonoPf.lean#L112-L125

import Definitions.hex_d6.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LocalSlices_LocSliceOf
import Definitions.hex_f7.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_PullMonoPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.PullMonoPf
universe u
variable {X : Scheme.{0}} (V : Scheme.{0})

theorem LateralTheory.E.PullMonoPf.PullMono_of : LateralTheory.E.LocSlicePf.PullMono := by sorry
