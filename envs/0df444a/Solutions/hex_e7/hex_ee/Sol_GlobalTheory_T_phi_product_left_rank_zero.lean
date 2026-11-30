-- Prove2me | solution 1 for GlobalTheory.T.phi_product_left_rank_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:15:04.429795+00:00
-- url     : https://prove2.me/submissions/d0a4b773-47dd-47a7-91b2-ceae721abec6

import Mathlib
import Definitions.hex_e9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiProductLeftRankZero
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_27.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiProductLeftRankZeroStatement
import Theorems.hex_fe.hex_b1.Thm_GlobalTheory_CompanionTheory_LeibOrd_GLZero_phiN_prodPGn_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ (i : ℕ) (τ : MRep k (i + 1)) (σ : GRep k 0) (h : (i + 1) + 0 = (i + 0) + 1), IsSmooth τ.ρ → IsSmooth σ.ρ → MIso (phiN ψ (mcast h (prodPGn τ σ))) (prodPGn (phiN ψ τ) σ) := by
  first | exact @GlobalTheory.CompanionTheory.LeibOrd.GLZero.phiN_prodPGn_zero | exact GlobalTheory.CompanionTheory.LeibOrd.GLZero.phiN_prodPGn_zero | (intros; apply GlobalTheory.CompanionTheory.LeibOrd.GLZero.phiN_prodPGn_zero <;> assumption)
end _root_.GlobalTheory.T
