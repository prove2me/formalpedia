-- Prove2me | Theorems.hex_3e.hex_65.Thm_GlobalTheory_LocOver_UnipOnto_eich_isom
-- name    : GlobalTheory.LocOver.UnipOnto.eich_isom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:37:40.541419+00:00
-- url     : https://prove2.me/theorems/3e659362-5c04-5a6a-8c06-fdcb5c03012e
-- title:
--   Unip Onto: eich isom
-- statement:
--   The Unip Onto construction uses the eich isom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameDualUnipotentGroupActsUnitriangularOnto.lean#L65-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameDualUnipotentGroupActsUnitriangularOnto.lean#L65-L73

import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualUnipotentGroupActsUnitriangularOnto
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {x v : V} {c : F}

theorem GlobalTheory.LocOver.UnipOnto.eich_isom (hxx : H.h x x = 0) (hxv : H.h x v = 0)
    (hc : 2 * algebraMap F E c + H.h v v = 0) (y y' : V) :
    H.h (eichF H x v c y) (eichF H x v c y') = H.h y y' := by sorry
