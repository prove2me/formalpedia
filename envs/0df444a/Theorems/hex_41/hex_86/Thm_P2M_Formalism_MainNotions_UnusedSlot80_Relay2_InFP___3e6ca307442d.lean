-- Prove2me | Theorems.hex_41.hex_86.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InFP___3e6ca307442d
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InFP___3e6ca307442d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:09:35.301213+00:00
-- url     : https://prove2.me/theorems/4186806a-1f20-5523-8b35-37c257a03788
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Relay2 In FP   3e6ca307442d: P2 M Formalism Main Notions Unused Slot80 Relay2 In FP   3e6ca307442d
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Relay2 In FP   3e6ca307442d construction uses the P2 M Formalism Main Notions Unused Slot80 Relay2 In FP   3e6ca307442d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L231-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L231-L239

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

theorem P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InFP___3e6ca307442d (T : LocLat G Qp LL O) (c : ZMod n) (e : ℕ) {f : LetA O n}
    (hf : ∃ u, W.γA W.gam f = u * f ∧ u ∈ W.AΔ) {x : W.DD T} (hx : Formalism.MainNotions.ArcLiftingSetup.InFP W T c e f x) :
    Formalism.MainNotions.ArcLiftingSetup.InFP W T c e f (W.γ T x) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«Relay2».«InFP_γ» := P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InFP___3e6ca307442d
