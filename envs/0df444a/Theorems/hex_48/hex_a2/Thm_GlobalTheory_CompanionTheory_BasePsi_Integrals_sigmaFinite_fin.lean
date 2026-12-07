-- Prove2me | Theorems.hex_48.hex_a2.Thm_GlobalTheory_CompanionTheory_BasePsi_Integrals_sigmaFinite_fin
-- name    : GlobalTheory.CompanionTheory.BasePsi.Integrals.sigmaFinite_fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:48:58.088376+00:00
-- url     : https://prove2.me/theorems/48a23d94-518b-5a71-b81e-a662b9d7e19a
-- title:
--   Integrals: sigma Finite fin
-- statement:
--   The Integrals construction uses the sigma Finite fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PureFunctionEnlargeFiniteSet.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PureFunctionEnlargeFiniteSet.lean#L41-L45

import Mathlib
import Definitions.hex_eb.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThPr
import Definitions.hex_1a.hex_2e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalUnitScalingHaarProductFormula
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_e1.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureFunctionEnlargeFiniteSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter GroundTheory.Global PositivityTheory.Rg.Base1 GlobalTheory.CompanionTheory.BasePsi
open scoped ENNReal NNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BasePsi GlobalTheory.CompanionTheory.BasePsi.Integrals
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.BasePsi.Integrals.sigmaFinite_fin (v : HeightOneSpectrum (𝓞 F)) (l : Measure (Fv F v)) (h : l.IsAddHaarMeasure) :
    SigmaFinite l := by sorry
