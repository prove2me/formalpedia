-- Prove2me | Theorems.hex_36.hex_a3.Thm_PositivityTheory_Rg_BcB_CG_GelP_isOpen_far
-- name    : PositivityTheory.Rg.BcB.CG.GelP.isOpen_far
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:51:34.506146+00:00
-- url     : https://prove2.me/theorems/36a36299-197a-5470-8b04-8c0790ad49ac
-- title:
--   Gel P: is Open far
-- statement:
--   The Gel P construction uses the is Open far property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/KernelDerivativeFarZero.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/KernelDerivativeFarZero.lean#L34-L39

import Definitions.hex_92.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableG
import Definitions.hex_ef.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHoldStatement
import Definitions.hex_81.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_MultHasCompactSupport
import Definitions.hex_64.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelActionEquivariantStatement
import Definitions.hex_f6.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativeCalculusHoldsStatement
import Definitions.hex_35.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_KernelDerivativeFarZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.GelP
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {U : Set H} (hU : IsOpen U) {l : H → ℝ} (hl : ContinuousOn l U)
include hU hl

theorem PositivityTheory.Rg.BcB.CG.GelP.isOpen_far (R : ℝ) : IsOpen (U ×ˢ U ∩ (fun p : H × H => (R + l p.1, l p.2)) ⁻¹' {q : ℝ × ℝ | q.1 < q.2}) := by sorry
