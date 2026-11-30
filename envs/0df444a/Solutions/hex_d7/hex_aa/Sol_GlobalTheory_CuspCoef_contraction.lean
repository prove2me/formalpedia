-- Prove2me | solution 1 for GlobalTheory.CuspCoef.contraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:23:16.23302+00:00
-- url     : https://prove2.me/submissions/0d38badd-f9d6-49e9-8500-0afb30fd4780

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanAntitone
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_d7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryAdmissibleMatrixCoefficient
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSupercuspidalOfIsCuspidal
import Theorems.hex_d0.hex_b6.Thm_GlobalTheory_CuspCoef_blk_two_stdSum
import Theorems.hex_76.hex_82.Thm_GlobalTheory_CentralExponent_exists_cong_subset
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_7d.hex_e9.Thm_GlobalTheory_GLDoubling_val_torusElt
import Theorems.hex_3e.hex_07.Thm_GlobalTheory_SmGL_CuspMax_mem_unipRad_iff_entries
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf



set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CuspCoef
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CuspCoef
theorem _root_.solution {N r t : ℕ} (h : r + t = N) {ϖ : kˣ} (hϖ : valuation k (ϖ : k) = uniformizer k)
    (u : GL (Fin N) k) (hu : u ∈ unipRad k (two (stdSum h))) (U : Set (GL (Fin N) k))
    (hU : U ∈ 𝓝 (1 : GL (Fin N) k)) :
    ∃ M : ℕ, ∀ ν : Fin N → ℤ, (∀ i j : Fin N, (i : ℕ) < r → r ≤ (j : ℕ) → (M : ℤ) ≤ ν i - ν j) →
      GlobalTheory.GLDoubling.torusElt k (Fin N) ϖ ν * u * (GlobalTheory.GLDoubling.torusElt k (Fin N) ϖ ν)⁻¹ ∈ U := by
  obtain ⟨γ, hγ, hsub⟩ := GlobalTheory.CentralExponent.exists_cong_subset (n := Fin N) hU
  have hγ0 : (0 : ValueGroupWithZero k) < γ := zero_lt_iff.2 γ.ne_zero
  have key : ∀ x : k, ∀ᶠ m : ℕ in atTop, valuation k ((ϖ : k) ^ m * x) < γ := by
    intro x
    by_cases hx : x = 0
    · exact Filter.Eventually.of_forall fun m => by simpa [hx] using hγ0
    · have hvx : valuation k x ≠ 0 := by simpa using hx
      obtain ⟨n, hn⟩ := exists_pow_lt₀ (uniformizer_lt_one (R := k)) (γ * (Units.mk0 _ hvx)⁻¹)
      filter_upwards [eventually_ge_atTop n] with m hm
      rw [map_mul, map_pow, hϖ]
      have h1 : uniformizer k ^ m ≤ uniformizer k ^ n :=
        pow_le_pow_right_of_le_one' uniformizer_lt_one.le hm
      have h2 : uniformizer k ^ m < γ * (valuation k x)⁻¹ := by simpa using h1.trans_lt hn
      exact (lt_mul_inv_iff₀ (zero_lt_iff.2 hvx)).1 h2
  have hall : ∀ᶠ m : ℕ in atTop, ∀ i j : Fin N,
      valuation k ((ϖ : k) ^ m * (u : Matrix (Fin N) (Fin N) k) i j) < γ :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => key _
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hall
  refine ⟨M, fun ν hν => hsub _ fun i j => ?_⟩
  have hinv : ((GlobalTheory.GLDoubling.torusElt k (Fin N) ϖ ν)⁻¹ : GL (Fin N) k) =
      GlobalTheory.GLDoubling.torusElt k (Fin N) ϖ (-ν) := by
    refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
    rw [Units.val_mul, GlobalTheory.GLDoubling.val_torusElt, GlobalTheory.GLDoubling.val_torusElt,
      Matrix.diagonal_mul_diagonal, Units.val_one, ← Matrix.diagonal_one]
    congr 1
    funext i
    rw [← zpow_add₀ (Units.ne_zero ϖ)]
    simp
  rw [hinv, Units.val_mul, Units.val_mul, GlobalTheory.GLDoubling.val_torusElt, GlobalTheory.GLDoubling.val_torusElt,
    Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hb := CuspMax.mem_unipRad_iff_entries.1 hu i j
  simp only [blk_two_stdSum] at hb
  by_cases hij : (i : ℕ) < r ∧ r ≤ (j : ℕ)
  · have hne : i ≠ j := by
      rintro rfl
      omega
    have hd := hν i j hij.1 hij.2
    obtain ⟨d, hdd⟩ : ∃ d : ℕ, ν i + (-ν) j = d := ⟨(ν i - ν j).toNat, by simp only [Pi.neg_apply]; omega⟩
    have e : (ϖ : k) ^ ν i * (u : Matrix (Fin N) (Fin N) k) i j * (ϖ : k) ^ ((-ν) j) =
        (ϖ : k) ^ d * (u : Matrix (Fin N) (Fin N) k) i j := by
      rw [mul_right_comm, ← zpow_add₀ (Units.ne_zero ϖ), hdd, zpow_natCast]
    rw [Matrix.one_apply_ne hne, sub_zero, e]
    exact hM d (by simp only [Pi.neg_apply] at hdd; omega) i j
  · have hu1 : (u : Matrix (Fin N) (Fin N) k) i j = (1 : Matrix (Fin N) (Fin N) k) i j := by
      refine hb fun hlt => hij ?_
      have key : ∀ x y : Bool, x < y → x = false ∧ y = true := by decide
      obtain ⟨h1, h2⟩ := key _ _ hlt
      simp only [decide_eq_false_iff_not, decide_eq_true_eq, not_le] at h1 h2
      exact ⟨h1, h2⟩
    rw [hu1]
    by_cases hij' : i = j
    · subst hij'
      rw [Matrix.one_apply_eq, mul_one, Pi.neg_apply, zpow_neg,
        mul_inv_cancel₀ (zpow_ne_zero _ (Units.ne_zero ϖ)), sub_self, map_zero]
      exact hγ0
    · rw [Matrix.one_apply_ne hij']
      simpa using hγ0
end GlobalTheory.CuspCoef
