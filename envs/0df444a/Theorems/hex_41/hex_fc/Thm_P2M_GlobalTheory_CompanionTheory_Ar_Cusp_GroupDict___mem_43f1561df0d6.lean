-- Prove2me | Theorems.hex_41.hex_fc.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Cusp_GroupDict___mem_43f1561df0d6
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Cusp_GroupDict___mem_43f1561df0d6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:26:24.105811+00:00
-- url     : https://prove2.me/theorems/41fcfafc-fc9a-59a0-a189-d170b50bd098
-- title:
--   P2 M Global Theory Companion Theory Ar Cusp Group Dict   mem 43f1561df0d6: P2 M Global Theory Companion Theory Ar Cusp Group Dict   mem 43f1561df0d6
-- statement:
--   The P2 M Global Theory Companion Theory Ar Cusp Group Dict   mem 43f1561df0d6 construction uses the P2 M Global Theory Companion Theory Ar Cusp Group Dict   mem 43f1561df0d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FirstMinimumIntegralBound.lean#L177-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FirstMinimumIntegralBound.lean#L177-L179

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_26.hex_44.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAttainedWithBoundsStatement
import Definitions.hex_ae.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumContinuousCuspWeightMeasurableStatement
import Definitions.hex_e3.hex_24.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumIntegralBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open GroundTheory.Automorphic
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ]
  [Module (𝓞 E) Λ] {Ψ : Type} [Fintype Ψ] {j j' n : ℕ} {F : UnivFam E Ψ j j' n g Λ}

theorem P2M_GlobalTheory_CompanionTheory_Ar_Cusp_GroupDict___mem_43f1561df0d6 (Δ : GroupDict F) (a) : Δ.π a ∈ ballDom F.q := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Cusp».«GroupDict».«π_mem» := P2M_GlobalTheory_CompanionTheory_Ar_Cusp_GroupDict___mem_43f1561df0d6
