-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PresRho.pow_mul_mem_Jp_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:59:30.135135+00:00
-- url     : https://prove2.me/submissions/c9d2a0ac-8281-4ff7-bda5-ea9f13b54c5a

import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_46.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleLoweringPowMemIdeal
import Theorems.hex_8e.hex_de.Thm_GlobalTheory_CompanionTheory_PresRho_mul_mem_Jp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory.Automorphic.HarishChandra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresRho
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.PresRho
theorem _root_.solution {F w : U n} {N N' : ℕ} (h : N ≤ N') (hw : F ^ N * w ∈ Jp n) :
    F ^ N' * w ∈ Jp n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [pow_add, mul_assoc]
  exact mul_mem_Jp _ hw
end GlobalTheory.CompanionTheory.PresRho
