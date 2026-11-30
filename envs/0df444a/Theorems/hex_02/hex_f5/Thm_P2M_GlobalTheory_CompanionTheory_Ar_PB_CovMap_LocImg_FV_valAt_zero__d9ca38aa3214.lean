-- Prove2me | Theorems.hex_02.hex_f5.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FV_valAt_zero__d9ca38aa3214
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FV_valAt_zero__d9ca38aa3214
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:14:00.593854+00:00
-- url     : https://prove2.me/theorems/02f5d048-467b-5d66-8fbe-e5c171cdb55c
-- title:
--   P2 M Global Theory Companion Theory Ar PB Cov Map Loc Img FV val At zero  d9ca38aa3214: P2 M Global Theory Companion Theory Ar PB Cov Map Loc Img FV val At zero  d9ca38aa3214
-- statement:
--   The P2 M Global Theory Companion Theory Ar PB Cov Map Loc Img FV val At zero  d9ca38aa3214 construction uses the P2 M Global Theory Companion Theory Ar PB Cov Map Loc Img FV val At zero  d9ca38aa3214 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FrameChangeUnderFieldMap.lean#L149-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FrameChangeUnderFieldMap.lean#L149-L150

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_a3.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AevalNeZeroOfNotMem
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_df.hex_57.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsBlkCover
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
import Definitions.hex_a5.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPointsStatement
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_71.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeScalarFactorStatement
import Definitions.hex_86.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeUnderFieldMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovMap GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg.FV
variable {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)] {Ω₂ : Type} [Field Ω₂]
  {x₂ : (Σ k, ι₂ k) → Ω₂} {zb : (Σ k, ι₂ k) → ℂ}

theorem P2M_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FV_valAt_zero__d9ca38aa3214 (hz : zb ∈ mcPts (mCoordIdeal x₂)) : valAt x₂ (0 : Ω₂) zb = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«PB».«CovMap».«LocImg».«FV».«valAt_zero'» := P2M_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FV_valAt_zero__d9ca38aa3214
