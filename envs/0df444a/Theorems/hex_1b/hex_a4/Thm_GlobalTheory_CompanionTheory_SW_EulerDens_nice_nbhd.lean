-- Prove2me | Theorems.hex_1b.hex_a4.Thm_GlobalTheory_CompanionTheory_SW_EulerDens_nice_nbhd
-- name    : GlobalTheory.CompanionTheory.SW.EulerDens.nice_nbhd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:31:34.817122+00:00
-- url     : https://prove2.me/theorems/1ba4d4e6-90c0-5f93-91ab-4a6ccbc60405
-- title:
--   Euler Dens: nice nbhd
-- statement:
--   The Euler Dens construction uses the nice nbhd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/GlobalProductGramFiberRankOne.lean#L301-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/GlobalProductGramFiberRankOne.lean#L301-L308

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_54.hex_fa.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleHaarPiRestrictedProductStatement
import Definitions.hex_a8.hex_df.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleHaarEqProductLocalMeasuresStatement
import Definitions.hex_24.hex_ff.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalGramFiberRankOneSetFormulaStatement
import Definitions.hex_d6.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjectionsStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_d6.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountableStatement
import Definitions.hex_91.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalProductGramFiberRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.EulerDens
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] GlobalTheory.CompanionTheory.SW.EulerDens.instLCv
attribute [local instance] GlobalTheory.CompanionTheory.SW.EulerDens.instSCv
attribute [local instance] GlobalTheory.CompanionTheory.SW.EulerDens.instBorv
attribute [local instance] GlobalTheory.CompanionTheory.SW.EulerDens.instBorf
attribute [local instance] GlobalTheory.CompanionTheory.SW.EulerDens.instLCf
attribute [local instance] GlobalTheory.CompanionTheory.SW.EulerDens.instSCf

theorem GlobalTheory.CompanionTheory.SW.EulerDens.nice_nbhd {v : HeightOneSpectrum (𝓞 F)} {lam : Measure (Fv F v)} (h : IsStdV v lam)
    {s : Fv F v} {n : Set (Fv F v)} (hn : n ∈ 𝓝 s) :
    ∃ V : Set (Fv F v), IsOpen V ∧ V ⊆ n ∧ 0 < lam V ∧ lam V < ⊤ := by sorry
