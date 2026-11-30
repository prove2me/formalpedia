-- Prove2me | Theorems.hex_34.hex_c4.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_LocFac_dec
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.LocFac.dec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:27:56.939919+00:00
-- url     : https://prove2.me/theorems/34c47ec7-24f0-4b06-9863-cb6f0b2a939d
-- title:
--   Loc Fac: dec
-- statement:
--   The Loc Fac construction uses the dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/TopLeCopiesSelf.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/TopLeCopiesSelf.lean#L45-L46

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_1e.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_TopLeCopiesSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.LocFac.dec {G H : Type} [Group G] [Group H] {j : H →* G} {p : G →* H} (h : LocFac j p) (g : G) :
    p ((j (p g))⁻¹ * g) = 1 := by sorry
