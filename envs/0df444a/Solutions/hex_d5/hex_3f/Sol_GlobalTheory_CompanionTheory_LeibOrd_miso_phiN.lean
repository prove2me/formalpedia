-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibOrd.miso_phiN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:29:58.310951+00:00
-- url     : https://prove2.me/submissions/e16c36e3-182c-403b-bef1-db7a9ccfdc7b

import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_ee.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPreservesIsomorphism
import Theorems.hex_9b.hex_09.Thm_GlobalTheory_CompanionTheory_LeibOrd_nonempty_twAct_equiv
import Theorems.hex_fc.hex_2f.Thm_GlobalTheory_CompanionTheory_LeibOrd_nonempty_twist_equiv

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibOrd
namespace GlobalTheory.CompanionTheory.LeibOrd
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (ψ : AddChar k Circle) (n : ℕ) (A B : MRep k (n + 1)) (h : MIso A B) : MIso (phiN ψ A) (phiN ψ B) := by
  have h1 : MIso (GlobalTheory.BZMir.MRep.phiM k ψ A) (GlobalTheory.BZMir.MRep.phiM k ψ B) := by
    obtain ⟨e⟩ := h
    unfold GlobalTheory.BZMir.MRep.phiM GlobalTheory.BZMir.phiMinus
    generalize_proofs hh
    exact nonempty_twAct_equiv e _ _ _ hh
  obtain ⟨e'⟩ := h1
  exact nonempty_twist_equiv e' _
end GlobalTheory.CompanionTheory.LeibOrd
