-- Prove2me | Theorems.hex_31.hex_f9.Thm_GlobalTheory_LocOver_UnipOnto_h_zero_right
-- name    : GlobalTheory.LocOver.UnipOnto.h_zero_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:55:59.130175+00:00
-- url     : https://prove2.me/theorems/31f95eab-ed14-51a4-abeb-dab5e1c69c25
-- title:
--   Unip Onto: h zero right
-- statement:
--   The Unip Onto construction uses the h zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameDualUnipotentGroupActsUnitriangularOnto.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameDualUnipotentGroupActsUnitriangularOnto.lean#L37-L38

import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualUnipotentGroupActsUnitriangularOnto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.UnipOnto
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)

theorem GlobalTheory.LocOver.UnipOnto.h_zero_right (x : V) : H.h x 0 = 0 := by sorry
