-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.KerAdj.cpt_zOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:44:16.858236+00:00
-- url     : https://prove2.me/submissions/85262630-a3a2-45d6-aada-d3c841c87195

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_06.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelExistence
import Definitions.hex_aa.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyEqOfAgreeGLs
import Definitions.hex_45.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqSumOfKernel
import Definitions.hex_0e.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerIntegralLeft
import Definitions.hex_b0.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionOrthCptZero
import Definitions.hex_f5.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveCptBoundedTime
import Definitions.hex_25.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorPairingAdjointStatement
import Definitions.hex_38.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WavePairingTimeSymmetryStatement
import Definitions.hex_63.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterOperatorPreservesWaveStatement
import Definitions.hex_e8.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterOperatorCommutesIntegralStatement
import Definitions.hex_64.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelActionEquivariantStatement
import Definitions.hex_92.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelAdjointRegularStatement
import Definitions.hex_3e.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveTimeAverageIsWaveStatement
import Definitions.hex_ca.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelDecomposition
import Theorems.hex_47.hex_10.Thm_GlobalTheory_CompanionTheory_RCalc_isOpen_GLs
import Theorems.hex_28.hex_22.Thm_GlobalTheory_CompanionTheory_WaveAll_isOpen_GLs
import Theorems.hex_10.hex_57.Thm_GlobalTheory_CompanionTheory_WaveKer_isOpen_GLs
import Theorems.hex_0c.hex_a4.Thm_GlobalTheory_CompanionTheory_WaveKer_zOp_germ
import Theorems.hex_df.hex_5d.Thm_GlobalTheory_CompanionTheory_WaveMult_Ibp_isOpen_GLs
import Theorems.hex_1b.hex_a1.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveSymm_isOpen_GLs
import Theorems.hex_bc.hex_ef.Thm_GlobalTheory_CompanionTheory_WaveMult_ZJoint_isOpen_GLs
import Theorems.hex_86.hex_af.Thm_GlobalTheory_CompanionTheory_WaveSpd_isOpen_GLs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.KerAdj
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.WaveMult.KerAdj
theorem _root_.solution (hL : LgFacts) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (w : List (Bool × ℕ)) {f : Mat n → V} (hf : Cpt f) : Cpt (zOp w f) := by
  obtain ⟨R, hR⟩ := hf
  refine ⟨R, fun y hy hlt => ?_⟩
  have hO : IsOpen (GLs n ∩ lg ⁻¹' Set.Ioi R) :=
    (hL n).2.2.2.1.continuousOn.isOpen_inter_preimage (GlobalTheory.CompanionTheory.WaveKer.isOpen_GLs n) isOpen_Ioi
  have h0 : f =ᶠ[𝓝 y] 0 := by
    filter_upwards [hO.mem_nhds ⟨hy, hlt⟩] with x hx
    exact hR x hx.1 hx.2
  exact (GlobalTheory.CompanionTheory.WaveKer.zOp_germ w h0).self_of_nhds
end GlobalTheory.CompanionTheory.WaveMult.KerAdj
