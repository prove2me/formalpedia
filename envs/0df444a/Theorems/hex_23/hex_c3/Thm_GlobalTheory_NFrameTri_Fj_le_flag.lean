-- Prove2me | Theorems.hex_23.hex_c3.Thm_GlobalTheory_NFrameTri_Fj_le_flag
-- name    : GlobalTheory.NFrameTri.Fj_le_flag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:34:49.736511+00:00
-- url     : https://prove2.me/theorems/23c3208f-b0a8-567a-861f-757bc8338027
-- title:
--   NFrame Tri: Fj le flag
-- statement:
--   The NFrame Tri construction uses the Fj le flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsFamilyUnitriangularChangeOfMemFrameUnipotent.lean#L107-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsFamilyUnitriangularChangeOfMemFrameUnipotent.lean#L107-L110

import Mathlib
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_ba.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFamilyUnitriangularChangeOfMemFrameUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
open GlobalTheory GlobalTheory.NFrameTri
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]

theorem GlobalTheory.NFrameTri.Fj_le_flag {H : HermSp M V} {r : ℕ} (Fr : FrameD H r) (j : ℕ) : Fr.Fj j ≤ flag E Fr.f j := by sorry
