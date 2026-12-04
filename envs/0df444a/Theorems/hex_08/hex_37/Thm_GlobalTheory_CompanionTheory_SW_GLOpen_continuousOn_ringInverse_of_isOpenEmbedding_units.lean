-- Prove2me | Theorems.hex_08.hex_37.Thm_GlobalTheory_CompanionTheory_SW_GLOpen_continuousOn_ringInverse_of_isOpenEmbedding_units
-- name    : GlobalTheory.CompanionTheory.SW.GLOpen.continuousOn_ringInverse_of_isOpenEmbedding_units
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:56:11.451821+00:00
-- url     : https://prove2.me/theorems/0837cf37-092b-512a-a83d-924cefb0612a
-- title:
--   GLOpen: continuous On ring Inverse of is Open Embedding units
-- statement:
--   The GLOpen construction uses the continuous On ring Inverse of is Open Embedding units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousOnRingInverseOfIsOpenEmbeddingUnits.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousOnRingInverseOfIsOpenEmbeddingUnits.lean#L9-L20

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_dc.hex_5d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_NDDefs
import Definitions.hex_10.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOnRingInverseOfIsOpenEmbeddingUnits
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.GLOpen

theorem GlobalTheory.CompanionTheory.SW.GLOpen.continuousOn_ringInverse_of_isOpenEmbedding_units
    (A : Type) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (hA : IsOpenEmbedding (Units.val : Aˣ → A)) :
    ContinuousOn (Ring.inverse : A → A) {x | IsUnit x} := by sorry
