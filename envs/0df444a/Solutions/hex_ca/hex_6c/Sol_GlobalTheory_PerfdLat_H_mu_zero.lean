-- Prove2me | solution 1 for GlobalTheory.PerfdLat.H_mu_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:40:10.086894+00:00
-- url     : https://prove2.me/submissions/0e36e49e-ef49-4847-8c2a-bf3efdee7387

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_ab.hex_88.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PadicActionConstInjective
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Theorems.hex_c9.hex_82.Thm_GlobalTheory_PerfdLat_not_isUnit_zeta_sub_one
import Theorems.hex_45.hex_b2.Thm_GlobalTheory_PerfdLat_mem_H_mu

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
theorem _root_.solution : H D (ConstTate.ofMu (eps S)) 0 = ⊤ ∧ base S 1 ≠ ⊤ := by
  refine ⟨eq_top_iff.2 fun x _ => (mem_H_mu D 0 x).2 ((mem_base S _).2 ⟨x, rfl⟩), fun h => ?_⟩
  obtain ⟨y, hy⟩ := (mem_base S (1 : Fin 1 → S.R)).1 (h ▸ Submodule.mem_top)
  exact not_isUnit_zeta_sub_one S (IsUnit.of_mul_eq_one _ (congrFun hy 0))
end GlobalTheory.PerfdLat
