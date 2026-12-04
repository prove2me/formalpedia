-- Prove2me | Theorems.hex_42.hex_46.Thm_GlobalTheory_HL_ToC_img_mul
-- name    : GlobalTheory.HL.ToC.img_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:08:17.404204+00:00
-- url     : https://prove2.me/theorems/42461942-292a-51a0-bfb0-365e627c6b43
-- title:
--   To C: img mul
-- statement:
--   The To C construction uses the img mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FramePairChangedDualVectors.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FramePairChangedDualVectors.lean#L27-L35

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualUnipotentGroupActsUnitriangularOnto
import Definitions.hex_25.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardLatticeDualVectorsChangeUnipotentStatement
import Definitions.hex_38.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairChangedDualVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.ToC
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
  {H : HermSp M V} {r k : ℕ}

theorem GlobalTheory.HL.ToC.img_mul (g k : V ≃ₗ[E] V) (Λ : Submodule M.L.O V) :
    LocNG.img (g * k) Λ = LocNG.img g (LocNG.img k Λ) := by sorry
