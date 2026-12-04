-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OneSurjC.down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:45:57.529766+00:00
-- url     : https://prove2.me/submissions/af7e1c8f-173d-4f83-baa0-bdc2d085b9d1

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem
import Theorems.hex_d3.hex_59.Thm_GlobalTheory_CompanionTheory_OneSurjC_Vn_mono
import Theorems.hex_d2.hex_94.Thm_GlobalTheory_CompanionTheory_OneSurjC_Vn_add
import Theorems.hex_c2.hex_7e.Thm_GlobalTheory_CompanionTheory_OneSurjC_Pv_add
import Theorems.hex_bb.hex_8d.Thm_GlobalTheory_CompanionTheory_OneSurjC_Pv_zero
import Theorems.hex_4b.hex_60.Thm_GlobalTheory_CompanionTheory_OneSurjC_Vn_zero
import Theorems.hex_48.hex_29.Thm_GlobalTheory_CompanionTheory_OneSurjC_Pv_D_mem
import Theorems.hex_d9.hex_ab.Thm_GlobalTheory_CompanionTheory_OneSurjC_step
import Theorems.hex_bb.hex_9c.Thm_P2M_GlobalTheory_CompanionTheory_OneSurjC_DD__ec828d7952d5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OneSurjC
universe w w'
variable {R : Type} [CommRing R]
variable {K : DCx.{w} R}
namespace GlobalTheory.CompanionTheory.OneSurjC
theorem _root_.solution (t : ℕ) (hex : ∀ s < t, ∀ p (y : K.X p s), K.dv p s y = 0 → y ∈ (K.col p).B s) {n : ℕ} {x : ∀ p q, K.X p q}
    (hx : x ∈ K.T n) (hD : K.D x = 0) (hs : Vn K t x) : ∃ w, Pv K n w ∧ Vn K t w ∧ K.D w = x := by
  induction t generalizing x with
  | zero =>
    refine ⟨0, Pv.zero _, Vn.zero _, ?_⟩
    rw [map_zero]
    funext p q
    exact (hs p q (Nat.zero_le _)).symm
  | succ t ih =>
    obtain ⟨w₁, h1, h2, h3⟩ := step hx hD hs (hex t (by omega))
    obtain ⟨w₂, k1, k2, k3⟩ := ih (fun s hs' => hex s (by omega)) (Submodule.sub_mem _ hx h1.D_mem)
      (by rw [map_sub, hD, DD', sub_zero]) h3
    refine ⟨w₁ + w₂, h1.add k1, (h2.add k2).mono, ?_⟩
    rw [map_add, k3]
    abel
end GlobalTheory.CompanionTheory.OneSurjC
