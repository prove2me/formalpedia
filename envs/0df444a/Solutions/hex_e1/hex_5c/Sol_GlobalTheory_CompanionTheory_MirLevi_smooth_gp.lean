-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MirLevi.smooth_gp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:45:32.005144+00:00
-- url     : https://prove2.me/submissions/9881061c-e79f-4af9-a71a-2469bb78c9ef

import Mathlib
import Definitions.hex_3a.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MvecLeviMulUv
import Definitions.hex_d0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMemTwKerPolyBall
import Definitions.hex_4a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicFourierExpansion
import Definitions.hex_bf.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjContinuous
import Definitions.hex_29.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInducedBallIndicatorStatement
import Definitions.hex_f7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantFiniteBallSumStatement
import Definitions.hex_e7.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionBallIndicatorSpanStatement
import Definitions.hex_11.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_PhiPG0
import Definitions.hex_a3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPgRankZeroHolds
import Theorems.hex_64.hex_13.Thm_GlobalTheory_CompanionTheory_BZMir_continuous_gpProj
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_dd.hex_8d.Thm_GlobalTheory_SmGL_isSmooth_comp
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_SmGL_isSmooth_extTensor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirLevi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E]
open GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.SmGL
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.MirLevi
theorem _root_.solution {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (m j : ℕ)
    (a : Representation ℂ (GL (Fin m) k) V) (b : Representation ℂ (Mir k j) W) (ha : IsSmooth a) (hb : IsSmooth b) :
    IsSmooth ((extTensor a b).comp (gpProj k m j)) :=
  isSmooth_comp (isSmooth_extTensor ha hb) _ (GlobalTheory.CompanionTheory.BZMir.continuous_gpProj k m j)
end GlobalTheory.CompanionTheory.MirLevi
