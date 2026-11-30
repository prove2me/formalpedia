-- Prove2me | Theorems.hex_48.hex_38.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_frobenius_relation_combination
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.frobenius_relation_combination
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:19:34.78326+00:00
-- url     : https://prove2.me/theorems/48385a3c-3420-5844-a000-08b5a8d7beb0
-- title:
--   Frobenius Power Series: frobenius relation combination
-- statement:
--   The Frobenius Power Series construction uses the frobenius relation combination property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/FrobeniusRelationCombination.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/FrobeniusRelationCombination.lean#L29-L38

import Definitions.hex_59.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ImportsAlt
import Definitions.hex_c2.hex_98.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DivAddLogbLeEightMulErrorScale
import Definitions.hex_4f.hex_53.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TruncatedCoefficientPoly
import Definitions.hex_e8.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_QPowMemOfGenerator
import Definitions.hex_f7.hex_0d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InFNcOfInFPOfArcSigmaLe
import Definitions.hex_ac.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLengthThreeMapLattice
import Definitions.hex_a2.hex_26.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLengthThreeInFPSmulPhiLambda
import Definitions.hex_33.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLengthThreeRepresentation
import Definitions.hex_35.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_AlgebraMapMemInvariants
import Definitions.hex_80.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Pi0MemADelta
import Definitions.hex_07.hex_f8.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FrobeniusRelationCombination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17 TypesA
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable [FiniteDimensional Qp LL]

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.frobenius_relation_combination {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (L q g₁ g₂ t B' aX : R)
    (κ₂ κ₁' κ₀ κ b₁ σ σ₁ E w S : ℕ) (V FY Φ y₂ y₃ : M)
    (h₂ : L ^ κ₂ • g₂ • (L ^ (κ₀ + κ) • V - L ^ σ • aX • Φ) = q • y₂)
    (h₃ : L ^ κ₁' • g₁ • (L ^ (b₁ + κ) • FY - L ^ (σ₁ + E + σ + w + S) • Φ) = q • y₃)
    (hrel : t * aX * L ^ b₁ = B' * L ^ (κ₀ + σ₁ + E + w + S)) :
    L ^ (κ₂ + κ₁' + κ₀ + κ + b₁) • (g₁ * g₂) • (t • V - B' • FY) =
      q • ((g₁ * t * L ^ (κ₁' + b₁)) • y₂ - (g₂ * B' * L ^ (κ₂ + κ₀)) • y₃) := by sorry
