-- Prove2me | solution 1 for GlobalTheory.PerfdLat.H_eq_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:37:29.068363+00:00
-- url     : https://prove2.me/submissions/c9b52cdc-7eb3-4bc7-9d58-52d7fb4e7a64

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_ab.hex_88.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PadicActionConstInjective
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Theorems.hex_a4.hex_0a.Thm_GlobalTheory_PerfdLat_isSMulRegular_zeta_sub_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector Ideal
open GlobalTheory GlobalTheory.PerfdLat
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
attribute [instance] PrismData.projective PrismData.finite
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
variable (D : PrismData p) {S : CycPerfd p}
variable {G : PDivGroup p S.R} (c : ConstTate (eps S) G)
namespace GlobalTheory.PerfdLat
theorem _root_.solution (h : Function.Surjective (inj D c)) (n : ℕ) : H D c n = base S G.height := by
  have hK : ∀ n x, x ∈ K D c n → ∃ y, x = muN S n • y := fun n => by
    induction n with
    | zero => rintro _ ⟨m, rfl⟩; obtain ⟨y, rfl⟩ := h m; exact ⟨y, coord_inj D c y⟩
    | succ n ih =>
      intro x hx
      obtain ⟨y, hy⟩ := ih _ hx
      refine ⟨piMap (phiInv p S.R) _ y, ?_⟩
      rw [← phiInv_muN, ← map_smulₛₗ, ← hy]
      exact funext fun j => (Dieudonne.phiInv_frobenius _).symm
  refine le_antisymm (fun x hx => ?_) (base_le_H D c n)
  obtain ⟨k, hk, hx⟩ := (mem_H D c n x).1 hx
  obtain ⟨y, rfl⟩ := hK _ _ hk
  rw [map_smulₛₗ, theta_muN, smul_comm] at hx
  exact (mem_base S x).2 ⟨_, funext fun j => isSMulRegular_zeta_sub_one S n (congrFun hx j)⟩
end GlobalTheory.PerfdLat
