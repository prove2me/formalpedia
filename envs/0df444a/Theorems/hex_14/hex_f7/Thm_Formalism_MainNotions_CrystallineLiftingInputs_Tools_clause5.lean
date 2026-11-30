-- Prove2me | Theorems.hex_14.hex_f7.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_clause5
-- name    : Formalism.MainNotions.CrystallineLiftingInputs.Tools.clause5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:17:58.543529+00:00
-- url     : https://prove2.me/theorems/14f7859b-5ac1-5b40-b546-c7ecb462064d
-- title:
--   Tools: clause5
-- statement:
--   The Tools construction uses the clause5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalClauseOfFrobeniusHyps.lean#L388-L613
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalClauseOfFrobeniusHyps.lean#L388-L613

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_c8.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusIterateUniformizerUnitProducts
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_cf.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLetter
import Definitions.hex_eb.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HodgeFontaineExactness_OneNotMemFilOne
import Definitions.hex_fa.hex_a2.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalClauseOfFrobeniusHyps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.Tools
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
open Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.SatW Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice Formalism.MainNotions.WachCoordinates.Br

theorem Formalism.MainNotions.CrystallineLiftingInputs.Tools.clause5 [IsDomain O] (hA : Formalism.MainNotions.LiftingTheory.CaseA W) (hR : RingA W)
    (hO : ∀ c : O, ((PD.p : ℕ) : O) * c = 0 → c = 0)
    {T : LocLat G Qp LL O} (hT : IsCrys PD T.ρ) (hmod : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T W.π₀)
    {H M η : ℕ} {hi : ZMod n → ℕ} (hHM : H < (PD.p - 1) * M) (h11 : 11 ≤ PD.p)
    (h5T : Formalism.MainNotions.DeltaInvariantLattices.p5 W T (fun _ => H) hi) {c : ZMod n}
    (hqη : ∀ x ∈ W.N T, (letE c : LetA O n) • x = x → Formalism.MainNotions.LiftingTheory.qp W ^ η • W.φD T x ∈ W.N T)
    (c1 : ∀ x ∈ W.NΔ T, ∃ y ∈ W.NΔ T, W.φD T (W.π₀ ^ M • x) = (W.π₀ ^ M * Formalism.MainNotions.WachCoordinates.qP W) • y)
    (c2 : ∀ w : W.DD T, InPM T M w → ∃! z : W.DD T, InPM T M z ∧ W.φD T z - z = w)
    (h2aK : Formalism.MainNotions.DeltaInvariantLattices.p2aK W T) (hInv : GrInj W) {σ : ℕ} {w z : W.DD T}
    (hw : InI W T c w) (htr : IsTrunc W T c 1 M η σ w z) :
    (∃ x : W.wachCocyclesDelta T, (x : W.DD T × W.DD T).1 = z ∧ InPN W T M (x : W.DD T × W.DD T).2) ∧
      (InPN W T 1 w → ∀ x : W.wachCocyclesDelta T, (x : W.DD T × W.DD T).1 = z →
        InPN W T M (x : W.DD T × W.DD T).2 → W.clK T x = 0) := by sorry
