-- Prove2me | Theorems.hex_32.hex_65.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_solData
-- name    : Formalism.MainNotions.UnusedSlot80.Relay2.solData
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:25:07.37936+00:00
-- url     : https://prove2.me/theorems/3265a36a-6a90-4791-af81-b6dcf28cfa69
-- title:
--   Relay2: sol Data
-- statement:
--   The Relay2 construction uses the sol Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L718-L730
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L718-L730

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

theorem Formalism.MainNotions.UnusedSlot80.Relay2.solData (T : LocLat G Qp LL O) (c : ZMod n) (hm : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T W.π₀)
    (h3 : ∀ (d : ℕ) (b : Fin d → W.DD T), Formalism.MainNotions.LiftingTheory.IsFrameΔ W T c b →
      ∀ z : W.DD T, (∃ z', Formalism.MainNotions.LiftingTheory.InNΔi W T c z' ∧ z = W.π₀ • z') → ∀ c₀ : Fin d → O,
        (∃ cf : ℕ → Fin d → LL, Formalism.MainNotions.LiftingTheory.IsSol W T c b z cf ∧ cf 0 = fun m => algebraMap O LL (c₀ m)) ∧
        ∀ cf : ℕ → Fin d → LL, Formalism.MainNotions.LiftingTheory.IsSol W T c b z cf → cf 0 = (fun m => algebraMap O LL (c₀ m)) →
          ∀ r m, Formalism.MainNotions.LiftingTheory.Bd W r (cf r m))
    (Z : W.DD T) (hZ : ∃ z', Formalism.MainNotions.LiftingTheory.InNΔi W T c z' ∧ Z = W.π₀ • z') :
    ∃ (d : ℕ) (b : Fin d → W.DD T) (cf : ℕ → Fin d → LL), Formalism.MainNotions.LiftingTheory.IsFrameΔ W T c b ∧
      Formalism.MainNotions.LiftingTheory.IsSol W T c b Z cf ∧ cf 0 = 0 ∧ ∀ r m, Formalism.MainNotions.LiftingTheory.Bd W r (cf r m) := by sorry
