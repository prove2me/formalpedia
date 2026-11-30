-- Prove2me | Theorems.hex_27.hex_a1.Thm_P2M_Formalism_BasicNotions_Examples__NZ_charZero_of_setting_1eaa1a24f3d2
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_charZero_of_setting_1eaa1a24f3d2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:31:57.602156+00:00
-- url     : https://prove2.me/theorems/27a12139-2238-5963-af7c-19e32c870036
-- title:
--   P2 M Formalism Basic Notions Examples  NZ char Zero of setting 1eaa1a24f3d2: P2 M Formalism Basic Notions Examples  NZ char Zero of setting 1eaa1a24f3d2
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ char Zero of setting 1eaa1a24f3d2 construction uses the P2 M Formalism Basic Notions Examples  NZ char Zero of setting 1eaa1a24f3d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevL.lean#L10-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevL.lean#L10-L28

import Definitions.hex_8a.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevK
import Definitions.hex_18.hex_21.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraGatC
import Definitions.hex_3a.hex_f8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.LevelValuationRings Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField Formalism.MainNotions.Inhab

theorem P2M_Formalism_BasicNotions_Examples__NZ_charZero_of_setting_1eaa1a24f3d2 {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
    [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O} (h : HidaSetting p n' W Qq O Kf ι σ j w) : CharZero Kf := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«charZero_of_setting» := P2M_Formalism_BasicNotions_Examples__NZ_charZero_of_setting_1eaa1a24f3d2
