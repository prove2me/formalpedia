-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibOrd.GLZero.phiN_prodPGn_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:22:25.21818+00:00
-- url     : https://prove2.me/submissions/dd5f4d61-2b22-4461-a83e-5297a2580689

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_ee.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPreservesIsomorphism
import Definitions.hex_e9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiProductLeftRankZero
import Theorems.hex_79.hex_76.Thm_GlobalTheory_CompanionTheory_LeibOrd_GLZero_miso_prodPGn_zero
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_CompanionTheory_LeibOrd_GLZero_miso_phiN_trT
import Theorems.hex_6b.hex_fe.Thm_GlobalTheory_CompanionTheory_LeibOrd_isSmooth_phiN
import Theorems.hex_d5.hex_3f.Thm_GlobalTheory_CompanionTheory_LeibOrd_miso_phiN
import Theorems.hex_86.hex_22.Thm_GlobalTheory_CompanionTheory_LeibOrd_miso_symm
import Theorems.hex_18.hex_81.Thm_GlobalTheory_CompanionTheory_LeibOrd_miso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.CompanionTheory.LeibOrd.GLZero
namespace GlobalTheory.CompanionTheory.LeibOrd.GLZero
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ (i : ℕ) (τ : MRep k (i + 1)) (σ : GRep k 0)
    (h : (i + 1) + 0 = (i + 0) + 1), IsSmooth τ.ρ → IsSmooth σ.ρ →
    MIso (phiN ψ (mcast h (prodPGn τ σ))) (prodPGn (phiN ψ τ) σ) := by
  intro k _ _ _ _ ψ _ _ i τ σ h hτ _
  have e1 : MIso (phiN ψ (mcast h (prodPGn τ σ))) (phiN ψ (⟨τ.V ⊗[ℂ] σ.V, trT τ.ρ σ.V⟩ : MRep k (i + 1))) :=
    miso_phiN k ψ (i + 0) _ _ (miso_prodPGn_zero τ σ hτ)
  exact miso_trans (miso_trans e1 (miso_phiN_trT ψ τ σ.V))
    (miso_symm (miso_prodPGn_zero (phiN ψ τ) σ (isSmooth_phiN ψ hτ)))
end GlobalTheory.CompanionTheory.LeibOrd.GLZero
