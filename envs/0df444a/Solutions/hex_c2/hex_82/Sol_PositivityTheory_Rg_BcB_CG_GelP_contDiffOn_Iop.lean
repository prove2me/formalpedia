-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.GelP.contDiffOn_Iop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:10:27.008978+00:00
-- url     : https://prove2.me/submissions/b435c7b7-7054-4c7b-87a8-1051c4df3b99

import Definitions.hex_92.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableG
import Definitions.hex_ef.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHoldStatement
import Definitions.hex_81.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_MultHasCompactSupport
import Definitions.hex_64.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelActionEquivariantStatement
import Definitions.hex_f6.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativeCalculusHoldsStatement
import Definitions.hex_35.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_KernelDerivativeFarZero
import Theorems.hex_8d.hex_a6.Thm_PositivityTheory_Rg_BcB_CG_GelP_contDiffOn_Iop_nat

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
variable [ProperSpace H] {Γ : Type} [TopologicalSpace Γ] [T2Space Γ] [SecondCountableTopology Γ] [MeasurableSpace Γ]
  [BorelSpace Γ] (μ : Measure Γ) [IsFiniteMeasureOnCompacts μ] {v : Γ → H} (hv : Continuous v) (hvU : ∀ y, v y ∈ U)
  (hlc : ∀ R, IsCompact {y | l (v y) ≤ R})
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {φ : Γ → B} (hφ : Continuous φ)
include hU hl hv hvU hlc hφ
namespace PositivityTheory.Rg.BcB.CG.GelP
theorem _root_.solution {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (L : A →L[ℝ] B →L[ℝ] W) {K : H → H → A} (hK : Good U l K) :
    ContDiffOn ℝ ∞ (fun x => ∫ y, L (K x (v y)) (φ y) ∂μ) U :=
  contDiffOn_infty.2 fun m => contDiffOn_Iop_nat hU hl μ hv hvU hlc hφ m L hK
end PositivityTheory.Rg.BcB.CG.GelP
