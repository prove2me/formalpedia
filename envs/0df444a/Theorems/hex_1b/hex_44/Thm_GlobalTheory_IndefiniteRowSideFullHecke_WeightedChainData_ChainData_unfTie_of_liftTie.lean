-- Prove2me | Theorems.hex_1b.hex_44.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WeightedChainData_ChainData_unfTie_of_liftTie
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.WeightedChainData.ChainData.unfTie_of_liftTie
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:17:38.212477+00:00
-- url     : https://prove2.me/theorems/1b449dc0-446b-5e7a-9f49-8169d08e8d0f
-- title:
--   Chain Data: unf Tie of lift Tie
-- statement:
--   The Chain Data construction uses the unf Tie of lift Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/WeightedChainData.lean#L213-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/WeightedChainData.lean#L213-L214

import Mathlib
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.WeightedChainData
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke.WeightedChainData.ChainData
variable {D : D7} {u : D.what₂.Word} {μ : D.what₂.Tup} (T : ChainData D u μ)

theorem GlobalTheory.IndefiniteRowSideFullHecke.WeightedChainData.ChainData.unfTie_of_liftTie (Tr : TaylorLogMetric.Tor D) (e : TaylorLogMetric.FamE D) (h : ∀ i < D.R.m, GL3Theta.liftTie D Tr e T.O i) : T.UnfTie := by sorry
