-- Prove2me | Theorems.hex_13.hex_6e.Thm_GlobalTheory_Unfold_GenLoc_img_selfDual
-- name    : GlobalTheory.Unfold.GenLoc.img_selfDual
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:57:15.03448+00:00
-- url     : https://prove2.me/theorems/136e5fa0-4e7e-5fad-bcd7-4837c711d01d
-- title:
--   Gen Loc: img self Dual
-- statement:
--   The Gen Loc construction uses the img self Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsGenericTermIffNoLocalDefectBaseFrames.lean#L33-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsGenericTermIffNoLocalDefectBaseFrames.lean#L33-L56

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_e1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitriangularFrameChangeLocalScalings
import Definitions.hex_1c.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnsignedLocalTermRowLatticeIsTerm
import Definitions.hex_80.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDatumOfTwoCongruentFramesStatement
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometryStatement
import Definitions.hex_5f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermDefectEqOfLatticeEqStatement
import Definitions.hex_36.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermAtBasePointOfFramesStatement
import Definitions.hex_dd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsGenericTermIffNoLocalDefectBaseFrames
import Theorems.hex_3b.hex_f2.Thm_GlobalTheory_LocOver_TermOver_img_selfDual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.GenLoc
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]

theorem GlobalTheory.Unfold.GenLoc.img_selfDual (H : HermSp M V) {g : V ≃ₗ[E] V} (hg : IsUnitary H g)
    {Λ : Submodule M.L.O V} (hΛ : H.IsSelfDual Λ) : H.IsSelfDual (img g Λ) := by sorry
