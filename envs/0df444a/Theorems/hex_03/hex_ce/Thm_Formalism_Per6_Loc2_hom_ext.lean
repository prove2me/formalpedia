-- Prove2me | Theorems.hex_03.hex_ce.Thm_Formalism_Per6_Loc2_hom_ext
-- name    : Formalism.Per6.Loc2.hom_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:09:58.200246+00:00
-- url     : https://prove2.me/theorems/03cedb42-60e6-5c91-9f5e-522d2347b1b0
-- title:
--   Loc2: hom ext
-- statement:
--   The Loc2 construction uses the hom ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/InstCommRingBcris.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/InstCommRingBcris.lean#L48-L52

import Mathlib
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_9c.hex_11.Def_GroundTheory_PAdicHodge_BdRField
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.Per6
open GroundTheory.PAdicHodge
variable {A : Type} [CommRing A] (a t : A)
variable {a t}

theorem Formalism.Per6.Loc2.hom_ext {E : Type} [CommRing E] {f g : Loc2 a t →+* E}
    (h : ∀ x, f (Loc2.mk₀ a t x) = g (Loc2.mk₀ a t x)) : f = g := by sorry
