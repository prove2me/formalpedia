-- Prove2me | solution 1 for GlobalTheory.AvChartCompare.IsPrimeUnder.pow_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:03:48.066136+00:00
-- url     : https://prove2.me/submissions/a59fd88a-6c19-4753-8227-a085a9a6c8e5

import Mathlib
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_90.hex_25.Def_ReciprocityTheory_DualLattices_ProdDvdOfIso
import Definitions.hex_62.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_LieMatrixCoordinates
import Definitions.hex_b4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NotIsUnitNatCastOfIsLocalHom
import Definitions.hex_1c.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscriminantGramUnit
import Definitions.hex_73.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniqueMaximalAbovePlace
import Definitions.hex_17.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DifferentPowerUnramifiedIff
import Definitions.hex_b7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpExistsEqAdd
import Theorems.hex_d9.hex_71.Thm_GlobalTheory_AvChartCompare_IsPrimeUnder_p_mem
import Theorems.hex_4c.hex_52.Thm_GlobalTheory_AvChartCompare_IsPrimeUnder_span_p_eq
import Theorems.hex_eb.hex_1a.Thm_GlobalTheory_Proof_different_power_unramified_iff_ow_p_torsionFree
import Theorems.hex_3d.hex_7e.Thm_GlobalTheory_T_different_power_unramified_iff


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
open scoped TensorProduct
open NumberField
open GlobalTheory GlobalTheory.AvChartCompare
open GlobalTheory.IndefiniteRowSideFullHecke.SplitUnramifiedPlaces
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
open GlobalTheory.AvChartCompare.IsPrimeUnder
variable {w : Place p R} {P : Ideal R}
variable [IsDedekindDomain R] [CharZero R]
variable [Module.Finite ℤ R]
namespace GlobalTheory.AvChartCompare.IsPrimeUnder
theorem _root_.solution (h : IsPrimeUnder w P) {i j : ℕ}
    (hij : P.map w.toOw ^ i = P.map w.toOw ^ j) : i = j := by
  have key : ∀ i j : ℕ, P.map w.toOw ^ i = P.map w.toOw ^ j → ¬ i < j := by
    intro i j hij hlt
    have h1 : Ideal.span {(p : w.Ow) ^ i} = Ideal.span {(p : w.Ow) ^ j} := by
      rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow, h.span_p_eq, ← pow_mul,
        ← pow_mul, mul_comm _ i, mul_comm _ j, pow_mul, pow_mul, hij]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (h1 ▸ Ideal.mem_span_singleton_self _)
    have h2 : ∀ (n : ℕ) (x : w.Ow), (p : w.Ow) ^ n * x = 0 → x = 0 := by
      intro n
      induction n with
      | zero => intro x hx; simpa using hx
      | succ n ih =>
        intro x hx
        exact GlobalTheory.Proof.different_power_unramified_iff.ow_p_torsionFree p R w x (ih _ (by linear_combination hx))
    have h3 := h2 i (1 - c * p ^ k * p) (by linear_combination -hc)
    apply h.2.2.1.ne_top
    rw [Ideal.eq_top_iff_one, sub_eq_zero.1 h3]
    exact Ideal.mul_mem_left _ _ h.p_mem
  exact le_antisymm (not_lt.1 (key j i hij.symm)) (not_lt.1 (key i j hij))
end GlobalTheory.AvChartCompare.IsPrimeUnder
