-- Prove2me | Theorems.hex_30.hex_d4.Thm_GlobalTheory_LocOver_UnipOnto_eich_mem
-- name    : GlobalTheory.LocOver.UnipOnto.eich_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:28:02.70845+00:00
-- url     : https://prove2.me/theorems/30d43fb7-8469-541b-b350-ec217de0c19c
-- title:
--   Unip Onto: eich mem
-- statement:
--   The Unip Onto construction uses the eich mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameDualUnipotentGroupActsUnitriangularOnto.lean#L352-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameDualUnipotentGroupActsUnitriangularOnto.lean#L352-L366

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
variable {H} {r : ℕ} (Fr : FrameD H r)

theorem GlobalTheory.LocOver.UnipOnto.eich_mem {x v : V} {c : F} (hx : x ∈ H.X Fr.f) (hxv : H.h x v = 0)
    (hc : 2 * algebraMap F E c + H.h v v = 0)
    (h2 : ∀ a : Fin r, H.h (Fr.f a.castSucc) v • x ∈ Fr.Fj a.val) :
    eichE H (X_iso Fr x hx x hx) hxv hc ∈ NUg Fr := by sorry
