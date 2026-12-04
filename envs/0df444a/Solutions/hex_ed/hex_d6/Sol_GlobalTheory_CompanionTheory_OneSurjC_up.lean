-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OneSurjC.up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:42:59.194945+00:00
-- url     : https://prove2.me/submissions/c13c067c-4755-448f-9452-7b1ca099132d

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem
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
theorem _root_.solution (a : ℕ) (hex : ∀ s, a < s → ∀ p (y : K.X p s), K.dv p s y = 0 → y ∈ (K.col p).B s) {n : ℕ} (k : ℕ)
    {x : ∀ p q, K.X p q} (hx : x ∈ K.T n) (hD : K.D x = 0) (hs : Vn K (a + 1 + k) x) :
    ∃ x' w, x' ∈ K.T n ∧ K.D x' = 0 ∧ Vn K (a + 1) x' ∧ Pv K n w ∧ x - x' = K.D w := by
  induction k generalizing x with
  | zero => exact ⟨x, 0, hx, hD, hs, Pv.zero _, by rw [map_zero, sub_self]⟩
  | succ k ih =>
    obtain ⟨w₁, h1, h2, h3⟩ := step (t := a + 1 + k) hx hD hs (hex _ (by omega))
    obtain ⟨x', w₂, k1, k2, k3, k4, k5⟩ := ih (Submodule.sub_mem _ hx h1.D_mem) (by rw [map_sub, hD, DD', sub_zero]) h3
    refine ⟨x', w₁ + w₂, k1, k2, k3, h1.add k4, ?_⟩
    rw [map_add, ← k5]
    abel
end GlobalTheory.CompanionTheory.OneSurjC
