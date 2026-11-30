-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibOrd.DerivTw.miso_phiM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:37:26.266717+00:00
-- url     : https://prove2.me/submissions/dcf7f271-109f-4585-b5db-be288177b442

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_ca.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeTwistedIso
import Theorems.hex_77.hex_43.Thm_GlobalTheory_CompanionTheory_LeibOrd_DerivTw_twAct_equiv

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.CompanionTheory.LeibOrd.DerivTw
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.LeibOrd.DerivTw
theorem _root_.solution (ψ : AddChar k Circle) {n : ℕ} {A B : MRep k (n + 1)} (h : MIso A B) :
    MIso (MRep.phiM k ψ A) (MRep.phiM k ψ B) := by
  obtain ⟨e⟩ := h
  exact twAct_equiv _ _ _ (levi_stab ψ n) e
end GlobalTheory.CompanionTheory.LeibOrd.DerivTw
