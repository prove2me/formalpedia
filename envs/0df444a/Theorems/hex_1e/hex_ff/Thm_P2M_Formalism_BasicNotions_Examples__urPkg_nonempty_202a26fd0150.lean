-- Prove2me | Theorems.hex_1e.hex_ff.Thm_P2M_Formalism_BasicNotions_Examples__urPkg_nonempty_202a26fd0150
-- name    : P2M_Formalism_BasicNotions_Examples__urPkg_nonempty_202a26fd0150
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:39:44.753286+00:00
-- url     : https://prove2.me/theorems/1effcd1f-30ab-5daf-a148-408c2db96a78
-- title:
--   P2 M Formalism Basic Notions Examples  ur Pkg nonempty 202a26fd0150: P2 M Formalism Basic Notions Examples  ur Pkg nonempty 202a26fd0150
-- statement:
--   The P2 M Formalism Basic Notions Examples  ur Pkg nonempty 202a26fd0150 construction uses the P2 M Formalism Basic Notions Examples  ur Pkg nonempty 202a26fd0150 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrPkgNonempty.lean#L37-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrPkgNonempty.lean#L37-L94

import Definitions.hex_3f.hex_90.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrRing
import Definitions.hex_d9.hex_ce.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrPkgNonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Ur IsLocalRing

theorem P2M_Formalism_BasicNotions_Examples__urPkg_nonempty_202a26fd0150 (l : ℕ) [hl : Fact l.Prime] (O0 : Type) [CommRing O0] [IsDomain O0]
    [IsDiscreteValuationRing O0] (j : O0 →+* ℂ_[l]) (hj : Function.Injective j) (hle : ∀ x, ‖j x‖ ≤ 1)
    (hlt : ∀ x ∈ maximalIdeal O0, ‖j x‖ < 1) : Nonempty (UrPkg l O0) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«urPkg_nonempty» := P2M_Formalism_BasicNotions_Examples__urPkg_nonempty_202a26fd0150
