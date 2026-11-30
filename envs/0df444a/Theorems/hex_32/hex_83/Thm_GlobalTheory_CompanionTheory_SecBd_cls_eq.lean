-- Prove2me | Theorems.hex_32.hex_83.Thm_GlobalTheory_CompanionTheory_SecBd_cls_eq
-- name    : GlobalTheory.CompanionTheory.SecBd.cls_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:05:26.389881+00:00
-- url     : https://prove2.me/theorems/32835de1-9cd4-5469-b8c5-af5cc6a9baea
-- title:
--   Sec Bd: cls eq
-- statement:
--   The Sec Bd construction uses the cls eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionNormBound.lean#L61-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionNormBound.lean#L61-L61

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_42.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RdSkewEqConst
import Definitions.hex_7c.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirOperatorFormula
import Definitions.hex_39.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevIntegrationByPartsStatement
import Definitions.hex_ad.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionNormBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecBd
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable [MeasurableSpace (G n)] (μ : Measure (G n)) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem GlobalTheory.CompanionTheory.SecBd.cls_eq {f : Mat n → V} (h : MemLp (fun y : G n => f y.val) 2 μ) : cls μ f = h.toLp _ := by sorry
