-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibOrd.DerivTw.iterPhi_mtw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:43:03.329729+00:00
-- url     : https://prove2.me/submissions/cbdadc33-8434-45f5-8b0b-85794de656de

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_ca.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeTwistedIso
import Theorems.hex_0a.hex_f7.Thm_GlobalTheory_CompanionTheory_LeibOrd_DerivTw_phiM_mtw
import Theorems.hex_89.hex_59.Thm_GlobalTheory_CompanionTheory_LeibOrd_DerivTw_miso_iterPhi
import Theorems.hex_c5.hex_29.Thm_GlobalTheory_CompanionTheory_LeibOrd_miso_refl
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.CompanionTheory.LeibOrd.DerivTw
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.LeibOrd.DerivTw
theorem _root_.solution (ψ : AddChar k Circle) {n : ℕ} (s : ℝ) : ∀ (j : ℕ) (X : MRep k (n + j)),
    MIso (iterPhi k ψ j (mtw X s)) (mtw (iterPhi k ψ j X) s)
  | 0, _ => miso_refl _
  | j + 1, X => miso_trans (miso_iterPhi ψ j (phiM_mtw ψ X s)) (solution ψ s j (MRep.phiM k ψ X))
end GlobalTheory.CompanionTheory.LeibOrd.DerivTw
