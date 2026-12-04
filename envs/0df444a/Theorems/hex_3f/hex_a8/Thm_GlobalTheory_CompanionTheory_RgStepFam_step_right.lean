-- Prove2me | Theorems.hex_3f.hex_a8.Thm_GlobalTheory_CompanionTheory_RgStepFam_step_right
-- name    : GlobalTheory.CompanionTheory.RgStepFam.step_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:03:59.509564+00:00
-- url     : https://prove2.me/theorems/3fa8c663-f5a1-5513-bc27-8e8f7f62d9f5
-- title:
--   Rg Step Fam: step right
-- statement:
--   The Rg Step Fam construction uses the step right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FamilyInduction.lean#L240-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FamilyInduction.lean#L240-L259

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_b3.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_Curves
import Definitions.hex_b9.hex_cb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FamilyInduction
import Theorems.hex_d2.hex_29.Thm_GlobalTheory_IterationConvergence_step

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
variable {X : GMod n} {ι : Type} {c : ι → X.V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ)}

theorem GlobalTheory.CompanionTheory.RgStepFam.step_right (hc : IsCoefFam ε X c) (z : ℂ) (i : ι) (j : Fin n) (u : (step X z).V)
    {Y g : Matrix (Fin n) (Fin n) ℂ} (hY : Formalism.REAL.inG ε Y) (hg : Formalism.REAL.inUJ ε g) :
    HasDerivAt (fun t : ℝ => stepCoef X z (c i) j u (g * NormedSpace.exp ((t : ℂ) • Y)))
      (stepCoef X z (c i) j (actM (step X z).E Y u) g) 0 := by sorry
