-- Prove2me | Theorems.hex_3e.hex_cc.Thm_P2M_PositivityTheory_ThKW_Sw_theta_trW__1c9a721a6202
-- name    : P2M_PositivityTheory_ThKW_Sw_theta_trW__1c9a721a6202
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:30:34.325063+00:00
-- url     : https://prove2.me/theorems/3eccf336-902e-569e-9147-f5a7b8aba3c0
-- title:
--   P2 M Positivity Theory Th KW Sw theta tr W  1c9a721a6202: P2 M Positivity Theory Th KW Sw theta tr W  1c9a721a6202
-- statement:
--   The P2 M Positivity Theory Th KW Sw theta tr W  1c9a721a6202 construction uses the P2 M Positivity Theory Th KW Sw theta tr W  1c9a721a6202 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/ContinuousDualG.lean#L219-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/ContinuousDualG.lean#L219-L231

import Mathlib
import Definitions.hex_86.hex_e8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_Imports
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionAutomorphySourceGroup
import Definitions.hex_37.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatH
import Definitions.hex_96.hex_f8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ContinuousDualG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.Sw
open Formalism.IndefR.DatumF GlobalTheory.DualSwap
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E)
variable {nS nT : ℕ} {JS JS' : Matrix (Fin nS) (Fin nS) E} {JT JT' : Matrix (Fin nT) (Fin nT) E}
  (hS : JS'ᵀ * JS = 1) (hT : JT'ᵀ * JT = 1) (ξ₀ : E) (ψ : AddChar (AF F) ℂ)
include hS hT

theorem P2M_PositivityTheory_ThKW_Sw_theta_trW__1c9a721a6202 {f : WOF F E nS nT → ℂ} (h : IsThetaFunOF σ JS JT ξ₀ ψ f) : IsThetaFunOF σ JT' JS' ξ₀ ψ (trW f) := by sorry

alias «PositivityTheory».«ThKW».«Sw».«theta_trW'» := P2M_PositivityTheory_ThKW_Sw_theta_trW__1c9a721a6202
