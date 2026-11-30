-- Prove2me | Theorems.hex_0e.hex_26.Thm_CrystallineSemistableComparison_RL_pd_mor
-- name    : CrystallineSemistableComparison.RL.pd_mor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:05:09.723903+00:00
-- url     : https://prove2.me/theorems/0e26906a-a0a1-5ccb-802b-2b1428999622
-- title:
--   RL: pd mor
-- statement:
--   The RL construction uses the pd mor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/ValuationSquareOfValuationMod.lean#L64-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/ValuationSquareOfValuationMod.lean#L64-L64

import Mathlib
import Definitions.hex_31.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComparableQuotientOfValuation
import Definitions.hex_a1.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SurjectivePreservesClosednessComparabilityStatement
import Definitions.hex_cf.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLocalInductionStatement
import Definitions.hex_53.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIdempotentComplementIffStatement
import Definitions.hex_c7.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLocalizationDichotomyStatement
import Definitions.hex_4a.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationOfLocalDichotomyStatement
import Definitions.hex_d4.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComparableModSquareLocalizationStatement
import Definitions.hex_22.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DichotomyOfComparableModSquareStatement
import Definitions.hex_62.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolynomialRootsOfClosedQuotientStatement
import Definitions.hex_e3.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsolutelyClosedPolynomialSplitsStatement
import Definitions.hex_7e.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsolutelyClosedUnitCoefficientRootStatement
import Definitions.hex_61.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewtonPolygonSlopeExistenceStatement
import Definitions.hex_51.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewtonApproximationOfDichotomyStatement
import Definitions.hex_a2.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewtonApproximationLocalToGlobalStatement
import Definitions.hex_e1.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowerDivisibilityRootExtractionStatement
import Definitions.hex_44.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsolutelyIntegrallyClosedOfNewtonStatement
import Definitions.hex_f2.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralLocalizationAwayInRingStatement
import Definitions.hex_e3.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalizationPreservesClosednessStatement
import Definitions.hex_fd.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationPowerIffStatement
import Definitions.hex_de.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleSurjectiveLocalSectionStatement
import Definitions.hex_58.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionOverIdempotentPropertiesStatement
import Definitions.hex_05.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionOrthogonalIdempotentSumStatement
import Definitions.hex_20.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerIdealTorsionFree
import Definitions.hex_81.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerQuotientExistsStatement
import Definitions.hex_ff.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerMorphismCompatibleStatement
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_c8.hex_b3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationSquareOfValuationMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R

theorem CrystallineSemistableComparison.RL.pd_mor : ∀ {S : Type} [CommRing S] {S' E E' : Type} [CommRing S'] [CommRing E] [CommRing E'] (π : S →+* E) (π' : S' →+* E') (I : Ideal S) (I' : Ideal S') {J : Ideal E} {J' : Ideal E'} (δ : DividedPowers J) (δ' : DividedPowers J') (F₀ : S →+* S') (F : E →+* E'), Function.Surjective π → PdI I → IsPd π I δ → IsPd π' I' δ' → (∀ x ∈ I, F₀ x ∈ I') → (∀ x, F (π x) = π' (F₀ x)) → DividedPowers.IsDPMorphism δ δ' F := by sorry
