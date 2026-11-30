-- Prove2me | Theorems.hex_10.hex_44.Thm_GlobalTheory_exists_finite_free_chart_away_of_atPrime
-- name    : GlobalTheory.exists_finite_free_chart_away_of_atPrime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:15:27.52393+00:00
-- url     : https://prove2.me/theorems/104403e7-0196-51af-8de1-05f464631ddb
-- title:
--   Global Theory: exists finite free chart away of at Prime
-- statement:
--   The Global Theory construction uses the exists finite free chart away of at Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointOpenLocalization.lean#L15-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointOpenLocalization.lean#L15-L45

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_d1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenPullbackLocalizationSpreadsStatement
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFreeSpreadsOutFromLocalizationStatement
import Definitions.hex_a8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenInfBasicOpenIsoTensor
import Definitions.hex_0e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointOpenLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem GlobalTheory.exists_finite_free_chart_away_of_atPrime : ∀ (R : Type) [CommRing R] (q : PrimeSpectrum R) (T : Scheme.{0}) (π : T ⟶ Sp R)
    [LocallyOfFinitePresentation π] [QuasiCompact π] [QuasiSeparated π]
    (C' : Type) [CommRing C'] [Algebra (Localization.AtPrime q.asIdeal) C']
    [Module.Finite (Localization.AtPrime q.asIdeal) C'] [Module.Free (Localization.AtPrime q.asIdeal) C']
    (U' : (pullback π (spMap (algebraMap R (Localization.AtPrime q.asIdeal)))).Opens) (e' : Sp C' ≅ U'.toScheme),
    e'.hom ≫ U'.ι ≫ pullback.snd π (spMap (algebraMap R (Localization.AtPrime q.asIdeal))) =
      spMap (algebraMap (Localization.AtPrime q.asIdeal) C') →
    (∀ t, pullback.snd π (spMap (algebraMap R (Localization.AtPrime q.asIdeal))) t =
      IsLocalRing.closedPoint (Localization.AtPrime q.asIdeal) → t ∈ U') →
    ∃ (r : R) (_ : r ∉ q.asIdeal) (C : Type) (_ : CommRing C) (_ : Algebra R C) (_ : Algebra (Localization.Away r) C)
      (_ : IsScalarTower R (Localization.Away r) C) (_ : Module.Finite (Localization.Away r) C)
      (_ : Module.Free (Localization.Away r) C) (U : T.Opens) (e : Sp C ≅ U.toScheme),
      e.hom ≫ U.ι ≫ π = spMap (algebraMap R C) ∧ ∀ t : T, π t = q → t ∈ U := by sorry
