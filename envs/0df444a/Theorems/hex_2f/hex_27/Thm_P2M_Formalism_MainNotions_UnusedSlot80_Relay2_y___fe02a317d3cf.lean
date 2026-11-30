-- Prove2me | Theorems.hex_2f.hex_27.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_y___fe02a317d3cf
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_Relay2_y___fe02a317d3cf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:06:42.97974+00:00
-- url     : https://prove2.me/theorems/2f275366-a173-5df1-93be-8013a6e2371b
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Relay2 y   fe02a317d3cf: P2 M Formalism Main Notions Unused Slot80 Relay2 y   fe02a317d3cf
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Relay2 y   fe02a317d3cf construction uses the P2 M Formalism Main Notions Unused Slot80 Relay2 y   fe02a317d3cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L1191-L1195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L1191-L1195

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

theorem P2M_Formalism_MainNotions_UnusedSlot80_Relay2_y___fe02a317d3cf (T : LocLat G Qp LL O) (c : ZMod n) (j σ : ℕ) {w τ : W.DD T}
    (hw : Formalism.MainNotions.ArcLiftingSetup.IsΔ W T w) (hτ : τ ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T c j) :
    Formalism.MainNotions.ArcLiftingSetup.IsΔ W T (Formalism.MainNotions.ArcLiftingSetup.lA W ^ σ • ((W.φD T) ^ j) w - τ) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«Relay2».«y_Δ» := P2M_Formalism_MainNotions_UnusedSlot80_Relay2_y___fe02a317d3cf
