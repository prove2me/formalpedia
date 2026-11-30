-- Prove2me | Theorems.hex_2b.hex_41.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_q_pow_dvd_of_level_vanishing
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.q_pow_dvd_of_level_vanishing
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:45:06.024489+00:00
-- url     : https://prove2.me/theorems/2b41c376-71e2-4119-88c7-fcc8103fd186
-- title:
--   Local Length Bound: q pow dvd of level vanishing
-- statement:
--   The Local Length Bound construction uses the q pow dvd of level vanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/IdempotentMemInvariantsLetter.lean#L147-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/IdempotentMemInvariantsLetter.lean#L147-L177

import Mathlib
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_ff.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLevEq
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_72.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSDivMem
import Definitions.hex_1e.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_GammaLevelsExpansion
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_H2Bound
import Definitions.hex_b1.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentMemInvariantsLetter
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.WachCoordinates
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable {W : LocWach PD LL O v n}
variable [IsDomain O]
variable [IsAdicComplete (Ideal.span {((PD.p : ℕ) : O)}) O]

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.q_pow_dvd_of_level_vanishing (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) (hA : Formalism.MainNotions.LiftingTheory.CaseA W)
    (hpu : ¬ IsUnit ((PD.p : ℕ) : O)) (hinj : Function.Injective (algebraMap O LL)) (a : ZMod n)
    (ζ : LL) (hζ : IsPrimitiveRoot ζ PD.p) :
    ∀ k : ℕ, ∀ g ∈ W.AΔ, (∀ j < k, coeff j (W.lev a ζ g) = 0) →
      ∃ h ∈ W.AΔ, (letE a : LetA O n) * g = qP W ^ k * h := by sorry
