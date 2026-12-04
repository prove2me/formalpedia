-- Prove2me | Theorems.hex_3d.hex_cc.Thm_GlobalTheory_FrobDense_frob_dense_goodSplit
-- name    : GlobalTheory.FrobDense.frob_dense_goodSplit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:33:46.884343+00:00
-- url     : https://prove2.me/theorems/3dccf01d-8d45-518a-aa58-6d03e31af8a9
-- title:
--   Frob Dense: frob dense good Split
-- statement:
--   The Frob Dense construction uses the frob dense good Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DenseFrobeniusGoodSplitPlaces.lean#L31-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DenseFrobeniusGoodSplitPlaces.lean#L31-L43

import Mathlib
import Definitions.hex_95.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BuiltEx
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily
import Definitions.hex_b0.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeEigenvalueSystemSetFiniteStatement
import Definitions.hex_f6.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalisationPointEigenSystemMemStatement
import Definitions.hex_51.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContainsAfterLocalizationStatement
import Definitions.hex_58.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralModelRepCoeffRingStatement
import Definitions.hex_93.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalisationCoefFieldFiniteRangeStatement
import Definitions.hex_55.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteCoefficientSetFrobeniusCharpolysStatement
import Definitions.hex_56.hex_38.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStdB
import Definitions.hex_66.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DenseFrobeniusGoodSplitPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial GlobalTheory.CoefDuty
noncomputable section
open GlobalTheory GlobalTheory.FrobDense

theorem GlobalTheory.FrobDense.frob_dense_goodSplit : ∀ (D : D7) (l : ℕ) (Q : Finset (PlE D.host)), l.Prime → GlobalTheory.RowTie.ChebSplit D.nd →
    Dense {σ : G D.host.E D.nd.Om | ∃ v : PlE D.host,
      (IsSplitPl D.host v ∧ v ∉ placesOver D.host.E l ∧ v ∉ placesS D l ∧ v ∉ Q) ∧
      ∃ B : ValuationSubring D.nd.Om, IsPlaceOver (F := D.host.E) B v ∧ IsFrob (F := D.host.E) B (normV v) σ} := by sorry
