-- Prove2me | Theorems.hex_07.hex_20.Thm_GlobalTheory_Tow_TowerRat_modN_ne_zero
-- name    : GlobalTheory.Tow.TowerRat.modN_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:19:06.92149+00:00
-- url     : https://prove2.me/theorems/0720d2a0-92c7-57d2-96ae-29f35e3cd6b9
-- title:
--   Tower Rat: mod N ne zero
-- statement:
--   The Tower Rat construction uses the mod N ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/IsLevDatHalfLatInd.lean#L37-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/IsLevDatHalfLatInd.lean#L37-L48

import Mathlib
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CompIntField
import Definitions.hex_1e.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsLevDatHalfLatInd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.IndefR.NX
open scoped TensorProduct
open Classical
open GlobalTheory GlobalTheory.Tow
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.Tow.TowerRat.modN_ne_zero {E : ExpSet D} {O : Type} [CommRing O] {C : CoefLat E O} {Base : Set (GA D E.W → ℂ)}
    {L1 FO : Subfield ℂ} (T : TowerRat E C Base L1 FO) : modN E 1 ≠ 0 := by sorry
