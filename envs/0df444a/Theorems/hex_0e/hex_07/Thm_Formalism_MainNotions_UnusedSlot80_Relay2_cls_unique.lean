-- Prove2me | Theorems.hex_0e.hex_07.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_cls_unique
-- name    : Formalism.MainNotions.UnusedSlot80.Relay2.cls_unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:09:48.454349+00:00
-- url     : https://prove2.me/theorems/0e0779be-9a39-5135-af0c-1a60d152dfa0
-- title:
--   Relay2: cls unique
-- statement:
--   The Relay2 construction uses the cls unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L1139-L1165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L1139-L1165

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

theorem Formalism.MainNotions.UnusedSlot80.Relay2.cls_unique (T : LocLat G Qp LL O) (M : ℕ) (hq : Formalism.MainNotions.ArcLiftingSetup.qA W ∈ W.AΔ)
    (hc1 : ∀ x ∈ W.NΔ T, Formalism.MainNotions.ArcLiftingSetup.InFN W T (W.π₀ ^ M * Formalism.MainNotions.ArcLiftingSetup.qA W) (W.φD T (W.π₀ ^ M • x)))
    (hc2 : ∀ z, Formalism.MainNotions.ArcLiftingSetup.InFN W T (W.π₀ ^ M) z →
      ∃ x, Formalism.MainNotions.ArcLiftingSetup.InFN W T (W.π₀ ^ M) x ∧ W.φD T x - x = z ∧
        ∀ x', Formalism.MainNotions.ArcLiftingSetup.InFN W T (W.π₀ ^ M) x' → W.φD T x' - x' = z → x' = x)
    {y : W.DD T} {x₁ x₂ : LatticeCohomology T.L} (h₁ : Formalism.MainNotions.ArcLiftingSetup.Cls W T M y x₁)
    (h₂ : Formalism.MainNotions.ArcLiftingSetup.Cls W T M y x₂) : x₁ = x₂ := by sorry
