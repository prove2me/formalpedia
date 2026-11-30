-- Prove2me | Theorems.hex_1f.hex_03.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_Ps_le_A__2a092b41061a
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_Relay2_Ps_le_A__2a092b41061a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:05:12.679526+00:00
-- url     : https://prove2.me/theorems/1f03051d-e3b4-563e-9c49-26729beb4a66
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Relay2 Ps le A  2a092b41061a: P2 M Formalism Main Notions Unused Slot80 Relay2 Ps le A  2a092b41061a
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Relay2 Ps le A  2a092b41061a construction uses the P2 M Formalism Main Notions Unused Slot80 Relay2 Ps le A  2a092b41061a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L1167-L1171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L1167-L1171

import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Relay2
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_UnusedSlot80_Relay2_Ps_le_A__2a092b41061a (hπ : W.π₀ ∈ W.AΔ) {Λ : LetA O n} (h : Λ ∈ Formalism.MainNotions.ArcLiftingSetup.Ps W) : Λ ∈ W.AΔ := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«Relay2».«Ps_le_AΔ» := P2M_Formalism_MainNotions_UnusedSlot80_Relay2_Ps_le_A__2a092b41061a
