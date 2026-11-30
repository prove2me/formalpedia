-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaGLLen.thetaQuot_finiteLength
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:43:03.36197+00:00
-- url     : https://prove2.me/submissions/c1e81af2-bdab-41f6-acc2-654d4dc11131

import Mathlib
import Definitions.hex_26.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibRepApply
import Definitions.hex_8a.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthCoinvariantsExactStatement
import Definitions.hex_f0.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTwistedRankQuotientStatement
import Definitions.hex_fb.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmegaEquivInducedFibreStatement
import Definitions.hex_25.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoinvariantsFiniteOfSmoothLeviStatement
import Definitions.hex_00.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreRepresentationSmoothStatement
import Definitions.hex_3d.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthCoinvariantsSwapStatement
import Definitions.hex_6f.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasFiniteLengthOfSubsingleton
import Theorems.hex_c8.hex_17.Thm_GlobalTheory_CompanionTheory_ThetaGLLen_coinv_of_equiv
import Theorems.hex_bf.hex_0a.Thm_GlobalTheory_CompanionTheory_ThetaGLLen_filt_finiteLength
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.OpenClosedSequences GlobalTheory.RankStrataProof GlobalTheory.CompanionTheory.ThetaGLLen Matrix Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaGLLen
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable {a b}
namespace GlobalTheory.CompanionTheory.ThetaGLLen
theorem _root_.solution (hBZ : GlobalTheory.Published.BernsteinZelevinskyFiniteness) {μ : kˣ →* ℂˣ}
    (hμ : IsSmoothChar μ) (χ : kˣ →* ℂˣ) : HasFiniteLength (thetaQuot a b μ χ) := by
  have hI : InductionFiniteLength k := (hBZ k).2.2.1
  have hN : ∀ x : Matrix b a k, x.rank < Fintype.card a + 1 := fun x =>
    Nat.lt_succ_of_le (rank_le_card_width x)
  exact coinv_of_equiv (toFilt μ⁻¹ _ hN) _
    (filt_finiteLength hI hμ.inv _ (Fintype.card a + 1) (Fintype.card a + 1) 0 (by omega))
end GlobalTheory.CompanionTheory.ThetaGLLen
