-- Prove2me | Theorems.hex_14.hex_69.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR__pow____a5a9ceed894a
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_ToolsR__pow____a5a9ceed894a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:26:52.210132+00:00
-- url     : https://prove2.me/theorems/1469f3c2-0f1f-5244-8c66-e5e740159788
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Tools R  pow    a5a9ceed894a: P2 M Formalism Main Notions Unused Slot80 Tools R  pow    a5a9ceed894a
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Tools R  pow    a5a9ceed894a construction uses the P2 M Formalism Main Notions Unused Slot80 Tools R  pow    a5a9ceed894a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LemmasUnramifiedOfRingCondition.lean#L124-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LemmasUnramifiedOfRingCondition.lean#L124-L131

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.ToolsR
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} {W : LocWach PD LL O v n}
open Formalism.MainNotions.WachCoordinates

theorem P2M_Formalism_MainNotions_UnusedSlot80_ToolsR__pow____a5a9ceed894a (hR : RingP W) : ∀ s : ℕ, ∃ a, (W.φA ^ s) W.π₀ = W.π₀ * a
  := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«ToolsR».«φpow_π₀» := P2M_Formalism_MainNotions_UnusedSlot80_ToolsR__pow____a5a9ceed894a
