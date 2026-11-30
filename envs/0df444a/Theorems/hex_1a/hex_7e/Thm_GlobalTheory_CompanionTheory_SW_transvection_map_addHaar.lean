-- Prove2me | Theorems.hex_1a.hex_7e.Thm_GlobalTheory_CompanionTheory_SW_transvection_map_addHaar
-- name    : GlobalTheory.CompanionTheory.SW.transvection_map_addHaar
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T12:12:22.641566+00:00
-- url     : https://prove2.me/theorems/1a7e07ec-3f3b-40c3-8e0b-094caa26d1b9
-- title:
--   SW: transvection map add Haar
-- statement:
--   The SW construction uses the transvection map add Haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/HaarInvariantUnderTransvection.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/HaarInvariantUnderTransvection.lean#L79-L81

import Mathlib
import Definitions.hex_92.hex_6d.Def_Formalism_UnipotentAdelicQuotients_SWXSDefs
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_1e.hex_37.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarInvariantUnderTransvection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Matrix
open scoped ENNReal NNReal

theorem GlobalTheory.CompanionTheory.SW.transvection_map_addHaar : ∀ (K : Type) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [LocallyCompactSpace K] [SecondCountableTopology K] [T2Space K] [MeasurableSpace K] [BorelSpace K] (ι : Type) [Fintype ι] [DecidableEq ι] (μ : Measure (ι → K)) [μ.IsAddHaarMeasure] (t : Matrix.TransvectionStruct ι K), μ.map (fun x => t.toMatrix *ᵥ x) = μ := by sorry
