-- Prove2me | Theorems.hex_45.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_not_mem_top
-- name    : GlobalTheory.CompanionTheory.Ar.PB.PFl.not_mem_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T04:05:12.709503+00:00
-- url     : https://prove2.me/theorems/45526940-b173-5498-abd6-b45cab5b7ddf
-- title:
--   PFl: not mem top
-- statement:
--   The PFl construction uses the not mem top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagBundlePartialBlockMap.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagBundlePartialBlockMap.lean#L52-L55

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_77.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UpVApply
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_32.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFromOrbitCharts
import Definitions.hex_18.hex_12.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HoloMapOfLocalProductCharts
import Definitions.hex_04.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalResolutionRegular
import Definitions.hex_38.hex_31.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalIntegrability
import Definitions.hex_6a.hex_27.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalDegreeBound
import Definitions.hex_e9.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalNormComparison
import Definitions.hex_ad.hex_03.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PRhoContinuous
import Definitions.hex_27.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockMapFrameRestriction
import Definitions.hex_75.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalResolutionOpen
import Definitions.hex_d2.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CardPIdxEqChoose
import Definitions.hex_07.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalDegreeEstimate
import Definitions.hex_61.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UpVSmul
import Definitions.hex_b5.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorMulSelf
import Definitions.hex_3a.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartImmersion
import Definitions.hex_3d.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagBundlePartialBlockMap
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
open GlobalTheory.CompanionTheory.Ar.PB.PFl
open GlobalTheory.CompanionTheory.Ar.Cmp.SncRes GlobalTheory.CompanionTheory.Ar.PB.WMan.Gen
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.PFl

theorem GlobalTheory.CompanionTheory.Ar.PB.PFl.not_mem_top {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] (z : (Σ k, ι k) → ℂ) :
    z ∉ mcPts (⊤ : Ideal (MRing ι)) := by sorry
