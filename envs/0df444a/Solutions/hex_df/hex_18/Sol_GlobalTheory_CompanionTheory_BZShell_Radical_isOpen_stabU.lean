-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZShell.Radical.isOpen_stabU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:53:02.807149+00:00
-- url     : https://prove2.me/submissions/a6aaa8a4-b3a6-45ab-ac88-3e825b2233c2

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_d0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMemTwKerPolyBall
import Definitions.hex_19.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRepsSumEqZero
import Definitions.hex_4a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicFourierExpansion
import Definitions.hex_76.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NondegenerateUnipotentPairingSchwartz
import Theorems.hex_0c.hex_75.Thm_GlobalTheory_CompanionTheory_MirFourier_continuous_unipIn
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.MirPair
open GlobalTheory.CompanionTheory.MirFourier
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.BZShell.Radical
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZShell.Radical
theorem _root_.solution {d : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (Mir k d) W)
    (hρ : IsSmooth ρ) (t : W) : IsOpen (stabU ρ t : Set (Multiplicative (Fin d → k))) :=
  (hρ t).preimage (continuous_unipIn d)
end GlobalTheory.CompanionTheory.BZShell.Radical
