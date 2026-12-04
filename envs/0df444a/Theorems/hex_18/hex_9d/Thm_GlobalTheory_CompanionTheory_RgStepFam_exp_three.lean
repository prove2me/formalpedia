-- Prove2me | Theorems.hex_18.hex_9d.Thm_GlobalTheory_CompanionTheory_RgStepFam_exp_three
-- name    : GlobalTheory.CompanionTheory.RgStepFam.exp_three
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:04:54.516935+00:00
-- url     : https://prove2.me/theorems/189d0ce8-dd5c-5733-8fc9-44d276159a9e
-- title:
--   Rg Step Fam: exp three
-- statement:
--   The Rg Step Fam construction uses the exp three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FamilyInduction.lean#L59-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FamilyInduction.lean#L59-L78

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_b3.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_Curves
import Definitions.hex_b9.hex_cb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FamilyInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgStepFam
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.CompanionTheory.RgStepFam.exp_three {A : Matrix (Fin n) (Fin n) ℂ} (hA : A * A * A = A) (τ : ℂ) :
    NormedSpace.exp (τ • A) = Complex.exp τ • ((1 / 2 : ℂ) • (A * A + A)) +
      Complex.exp (-τ) • ((1 / 2 : ℂ) • (A * A - A)) + (1 - A * A) := by sorry
