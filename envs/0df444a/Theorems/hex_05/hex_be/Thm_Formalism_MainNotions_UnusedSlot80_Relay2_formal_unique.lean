-- Prove2me | Theorems.hex_05.hex_be.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_formal_unique
-- name    : Formalism.MainNotions.UnusedSlot80.Relay2.formal_unique
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:09:22.662529+00:00
-- url     : https://prove2.me/theorems/05be7e86-4026-5950-bb1d-c6caeda016e8
-- title:
--   Relay2: formal unique
-- statement:
--   The Relay2 construction uses the formal unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L358-L408
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L358-L408

import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.MainNotions.UnusedSlot80.Relay2.formal_unique (T : LocLat G Qp LL O) (c : ZMod n)
    (hinj : Function.Injective (algebraMap O LL))
    (hO2 : ∀ x : LL, 0 ≤ v x → ∃ o : O, algebraMap O LL o = x) (hπ : W.π₀ ∈ W.AΔ)
    (hw : ∃ w : (LetA O n)ˣ, W.π₀ = (w : LetA O n) * letπ ^ (PD.p - 1))
    (h1 : ∀ (r : ℕ) (x : W.DD T), Formalism.MainNotions.LiftingTheory.InNΔi W T c x → ∃ x', Formalism.MainNotions.LiftingTheory.InNΔi W T c x' ∧
      W.γ T (W.π₀ ^ r • x) - W.π₀ ^ r • x = (Formalism.MainNotions.LiftingTheory.u₁ W ^ r - 1) • (W.π₀ ^ r • x) +
        W.π₀ ^ (r + 1) • x')
    (h2 : ∀ r : ℕ, 1 ≤ r →
      v (algebraMap O LL (Formalism.MainNotions.LiftingTheory.u₁ W ^ r - 1)) = ((1 + padicValNat PD.p r : ℕ) : WithTop ℚ))
    (R : ℕ) (E : W.DD T) (hE : ∃ E', Formalism.MainNotions.LiftingTheory.InNΔi W T c E' ∧ E = W.π₀ • E')
    (hγ : ∃ z, Formalism.MainNotions.LiftingTheory.InNΔi W T c z ∧ W.γ T E - E = W.π₀ ^ R • z) :
    ∃ (k : ℕ) (x : W.DD T), Formalism.MainNotions.LiftingTheory.InNΔi W T c x ∧ Formalism.MainNotions.ArcLiftingSetup.lA W ^ k • E = W.π₀ ^ R • x := by sorry
