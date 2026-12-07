-- Prove2me | Theorems.hex_13.hex_4b.Thm_GlobalTheory_CompanionTheory_IwasawaShell_unipotent_integral_mem_compact
-- name    : GlobalTheory.CompanionTheory.IwasawaShell.unipotent_integral_mem_compact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:32.951233+00:00
-- url     : https://prove2.me/theorems/134b2665-d8e3-5edf-899a-5b66659dfb5e
-- title:
--   Iwasawa Shell: unipotent integral mem compact
-- statement:
--   The Iwasawa Shell construction uses the unipotent integral mem compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaRegionMeasureBound.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaRegionMeasureBound.lean#L51-L59

import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_2b.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupCosetDecomposition
import Definitions.hex_55.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaRegionMeasureBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwasawaShell
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.IwasawaShell.unipotent_integral_mem_compact {y : F} (hy : y ∈ 𝒪[F]) : Ad3.uni2 y ∈ GLnLocal.integralGL F 2 := by sorry
