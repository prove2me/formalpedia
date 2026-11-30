-- Prove2me | Theorems.hex_01.hex_5e.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_solOK_add
-- name    : Formalism.MainNotions.UnusedSlot80.Relay2.solOK_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:10:37.184419+00:00
-- url     : https://prove2.me/theorems/015eacbf-f4e4-5912-be17-7754953de91c
-- title:
--   Relay2: sol OK add
-- statement:
--   The Relay2 construction uses the sol OK add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L522-L532
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L522-L532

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

theorem Formalism.MainNotions.UnusedSlot80.Relay2.solOK_add (T : LocLat G Qp LL O) (c : ZMod n) (M : ℕ) {Z₁ Z₂ S₁ S₂ : W.DD T} {κ₁ κ₂ : ℕ}
    (h₁ : SolOK W T c M Z₁ κ₁ S₁) (h₂ : SolOK W T c M Z₂ κ₂ S₂) :
    SolOK W T c M (Z₁ + Z₂) (κ₁ + κ₂)
      (Formalism.MainNotions.ArcLiftingSetup.lA W ^ κ₂ • S₁ + Formalism.MainNotions.ArcLiftingSetup.lA W ^ κ₁ • S₂) := by sorry
