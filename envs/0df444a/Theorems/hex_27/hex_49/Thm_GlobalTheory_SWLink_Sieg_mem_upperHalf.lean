-- Prove2me | Theorems.hex_27.hex_49.Thm_GlobalTheory_SWLink_Sieg_mem_upperHalf
-- name    : GlobalTheory.SWLink.Sieg.mem_upperHalf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:18:20.738871+00:00
-- url     : https://prove2.me/theorems/2749a549-5fec-5ee8-8a0a-dc1d217c030d
-- title:
--   Sieg: mem upper Half
-- statement:
--   The Sieg construction uses the mem upper Half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelParabolicChartLeviBlock.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelParabolicChartLeviBlock.lean#L60-L62

import Mathlib
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixTwoByTwoFinTranspose
import Definitions.hex_fb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelParabolicChartLeviBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.SWLit
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (UA incM ratU)
open GlobalTheory.WeilM (Darboux symp schA thetaSum UG)
open GlobalTheory.SiegelFormula (coord)
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SWLink
open GlobalTheory GlobalTheory.SWLink GlobalTheory.SWLink.Sieg
variable {D : D7} {n : ℕ}

theorem GlobalTheory.SWLink.Sieg.mem_upperHalf {x : Fin (n + n) → AE D} :
    x ∈ StdUnn.upperHalf D n ↔ ∀ i : Fin n, x (finSumFinEquiv (Sum.inr i : Fin n ⊕ Fin n)) = 0 := by sorry
