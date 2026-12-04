-- Prove2me | solution 1 for GlobalTheory.PerfdLat.H_eq_map_thetaK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:08:25.268041+00:00
-- url     : https://prove2.me/submissions/ae8230fd-a566-4a09-a897-022dcf67eb63

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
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
open CategoryTheory WittVector TensorProduct
open GlobalTheory GlobalTheory.PerfdLat
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
variable (D : PrismData p) {S : CycPerfd p} {G : PDivGroup p S.R} (c : ConstTate (eps S) G)
namespace GlobalTheory.PerfdLat
theorem _root_.solution (n : ℕ) {v : S.R} (hv : zeta S.ε 1 - 1 = (zeta S.ε (n + 1) - 1) * v) :
    H D c n = (thetaK D c (n + 1)).map (LinearMap.lsmul S.R _ v) := by
  ext x
  rw [mem_H, hv]
  constructor
  · rintro ⟨k, hk, h⟩
    exact ⟨_, ⟨k, hk, rfl⟩, funext fun j => isSMulRegular_zeta_sub_one S n ((mul_smul ..).symm.trans (congrFun h j))⟩
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, hk, mul_smul ..⟩
end GlobalTheory.PerfdLat
