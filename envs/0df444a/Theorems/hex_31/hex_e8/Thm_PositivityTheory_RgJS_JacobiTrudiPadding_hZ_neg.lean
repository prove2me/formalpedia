-- Prove2me | Theorems.hex_31.hex_e8.Thm_PositivityTheory_RgJS_JacobiTrudiPadding_hZ_neg
-- name    : PositivityTheory.RgJS.JacobiTrudiPadding.hZ_neg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:34:06.303815+00:00
-- url     : https://prove2.me/theorems/31e887e8-83b0-599b-8ecd-0bc52edde27a
-- title:
--   Jacobi Trudi Padding: h Z neg
-- statement:
--   The Jacobi Trudi Padding construction uses the h Z neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/JacobiTrudiPadding/JacobiTrudiPadding.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/JacobiTrudiPadding/JacobiTrudiPadding.lean#L12-L13

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_82.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_JacobiTrudiPadding_JacobiTrudiPadding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.JacobiTrudiPadding

theorem PositivityTheory.RgJS.JacobiTrudiPadding.hZ_neg {m : ℕ} (α : Fin m → ℂ) {z : ℤ} (hz : z < 0) : hZ z α = 0 := by sorry
