-- Prove2me | Theorems.hex_09.hex_78.Thm_GlobalTheory_HL_AbstractBound_ngAt
-- name    : GlobalTheory.HL.AbstractBound.ngAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:04:44.703641+00:00
-- url     : https://prove2.me/theorems/09781762-803d-42ad-9251-1481fe578bda
-- title:
--   Abstract Bound: ng At
-- statement:
--   The Abstract Bound construction uses the ng At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianDoubleCosetAmplitudeBoundLocal.lean#L54-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianDoubleCosetAmplitudeBoundLocal.lean#L54-L80

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_ca.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermExponentsNonnegAndDefectGroupBound
import Definitions.hex_ed.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonzeroDefectHeightPowerAbsorbsConstants
import Definitions.hex_51.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Equality
import Definitions.hex_ef.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmpSqLeHeightMulMass
import Definitions.hex_3c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NotField
import Definitions.hex_09.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLocalSumsEqConstMulCoordinateSumsStatement
import Definitions.hex_e1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesLocalHeightEqResidueCardStatement
import Definitions.hex_65.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetAmplitudeBoundLocal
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
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.AbstractBound

theorem GlobalTheory.HL.AbstractBound.ngAt : ∀ (C : ℝ), 39 ≤ C → ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r k : ℕ) (P : LocNG.FPair H r), 4 * r + 7 ≤ k → Module.finrank E V = k + 2 * r + 1 → P.RelG (LocNG.theta M) → LocNG.NGAt k P C := by sorry
