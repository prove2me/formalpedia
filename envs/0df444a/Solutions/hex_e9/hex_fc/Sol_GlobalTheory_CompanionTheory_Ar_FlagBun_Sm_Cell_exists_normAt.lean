-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.exists_normAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:28:48.081586+00:00
-- url     : https://prove2.me/submissions/5021ace8-5118-4f86-990d-5d1b70dd26d3

import Mathlib
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_73.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DetMulExpand
import Definitions.hex_f0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitOfSumEqOne
import Theorems.hex_ed.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_Cell_kMinor_mul_expand
import Theorems.hex_3b.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_Cell_kMinor_mul_div_mem
import Theorems.hex_b1.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_Cell_exists_unit_of_sum_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
theorem _root_.solution {F : Type} [Field F] (O : Subring F) [IsLocalRing O] {n r : ℕ}
    (A : Matrix (Fin n) (Fin r) F) (N : Matrix (Fin r) (Fin n) F) (hA : ∀ a b, A a b ∈ O)
    (hN : ∀ a b, N a b ∈ O) (hNA : N * A = 1) (Y : Matrix (Fin r) (Fin r) F) (k : ℕ) (hk : k ≤ r)
    (J : Fin k → Fin n) (hJ : NormAt O (A * Y) k hk J) : ∃ I, NormAt O Y k hk I := by
  obtain ⟨hP, hr⟩ := hJ
  set P := kMinor (A * Y) k hk J with hPdef
  have hY : Y = N * (A * Y) := by rw [← Matrix.mul_assoc, hNA, Matrix.one_mul]
  have hyO : ∀ I, kMinor Y k hk I / P ∈ O := fun I => by
    rw [hY]
    exact kMinor_mul_div_mem O N (A * Y) k hk P hN hr I
  have h1 : ∑ I : Fin k → Fin r, (∏ a, A (J a) (I a)) * (kMinor Y k hk I / P) = 1 := by
    have : P = ∑ I : Fin k → Fin r, (∏ a, A (J a) (I a)) * kMinor Y k hk I := kMinor_mul_expand A Y k hk J
    simp only [← mul_div_assoc]
    rw [← Finset.sum_div, ← this, div_self hP]
  obtain ⟨I, -, hne, hinv⟩ := exists_unit_of_sum_eq_one O Finset.univ _
    (fun I _ => O.mul_mem (O.prod_mem fun a _ => hA _ _) (hyO I)) h1
  have hc : (∏ a, A (J a) (I a)) ≠ 0 := left_ne_zero_of_mul hne
  have hd : kMinor Y k hk I / P ≠ 0 := right_ne_zero_of_mul hne
  have hy : kMinor Y k hk I ≠ 0 := fun h => hd (by rw [h, zero_div])
  refine ⟨I, hy, fun I' => ?_⟩
  have e : kMinor Y k hk I' / kMinor Y k hk I =
      (kMinor Y k hk I' / P) * ((∏ a, A (J a) (I a)) * ((∏ a, A (J a) (I a)) * (kMinor Y k hk I / P))⁻¹) := by
    field_simp
  rw [e]
  exact O.mul_mem (hyO I') (O.mul_mem (O.prod_mem fun a _ => hA _ _) hinv)
end GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
