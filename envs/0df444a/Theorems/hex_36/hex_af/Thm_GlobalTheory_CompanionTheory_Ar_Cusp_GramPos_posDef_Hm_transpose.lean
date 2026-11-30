-- Prove2me | Theorems.hex_36.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_GramPos_posDef_Hm_transpose
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.GramPos.posDef_Hm_transpose
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:56:06.533774+00:00
-- url     : https://prove2.me/theorems/36af3ae1-5bcc-5ae5-91b0-28d0c4975a49
-- title:
--   Gram Pos: pos Def Hm transpose
-- statement:
--   The Gram Pos construction uses the pos Def Hm transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GramDetPosIffLinearIndependent.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GramDetPosIffLinearIndependent.lean#L15-L25

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_4f.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramDetPosIffLinearIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.GramPos
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ]
  [Module (𝓞 E) Λ]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.GramPos.posDef_Hm_transpose (R : RiemLat E g Λ) : (R.Hmᵀ).PosDef := by sorry
