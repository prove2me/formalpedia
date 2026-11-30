-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Twist.FullRank.card_le_of_rows_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:14:24.007445+00:00
-- url     : https://prove2.me/submissions/343aa712-602c-4f9a-a65d-a7db4d7b4a09

import Mathlib
import Definitions.hex_0e.hex_65.Def_Formalism_LatticeRigidity_HeightMinimum_PackingCountGeometricMean
import Definitions.hex_b8.hex_33.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_NormDetLeFactorialMulProd
import Theorems.hex_56.hex_ba.Thm_GlobalTheory_CompanionTheory_Twist_FullRank_rowMap_sub
import Theorems.hex_ec.hex_bc.Thm_GlobalTheory_CompanionTheory_Twist_FullRank_one_le_mul_norm_rowMap
import Theorems.hex_2c.hex_41.Thm_Formalism_SA_P_card_le_of_separated


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Twist GlobalTheory.CompanionTheory.Twist.FullRank
variable {E : Type} [Field E] {ι : Type} [Fintype ι] {a : ℕ}
namespace GlobalTheory.CompanionTheory.Twist.FullRank
theorem _root_.solution (R : Subring E) [Nonempty ι] (ε : ι → E →+* ℂ)
    (hprod : ∀ z ∈ R, z ≠ 0 → 1 ≤ ∏ i, ‖ε i z‖) {d n₀ : ℕ} (hn₀ : 0 < n₀)
    (A : ι → Matrix (Fin a) (Fin a) ℂ) (hA : ∀ i, ‖(A i).det‖ = 1) {T : ℝ} (hT : 1 ≤ T)
    (F : Finset (Matrix (Fin d) (Fin a) E))
    (hF : ∀ γ ∈ F, γ.rank = a ∧ (∀ i j, (n₀ : E) * γ i j ∈ R) ∧
      ∀ k, ‖rowMap ε A (γ k)‖ ≤ T) :
    (F.card : ℝ) ≤ ((1 + 2 * ((n₀ : ℝ) ^ a * a.factorial)) * T ^ (a + 1)) ^
      (Module.finrank ℝ (ι → Fin a → ℂ) * d) := by
  classical
  have hn₀' : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hT0 : 0 < T := by linarith
  set K : ℝ := (n₀ : ℝ) ^ a * a.factorial with hK
  have hK0 : 0 < K := by positivity
  rcases F.eq_empty_or_nonempty with rfl | ⟨γ₀, hγ₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨hr₀, hi₀, hy₀⟩ := hF γ₀ hγ₀
  set S : Finset (Fin a → E) := F.biUnion (fun γ => Finset.univ.image (fun k => γ k)) with hSdef
  have hS : ∀ x ∈ S, ∃ γ ∈ F, ∃ k, γ k = x := by
    intro x hx
    obtain ⟨γ, hγ, hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hx
    exact ⟨γ, hγ, k, hk⟩
  have hSint : ∀ x ∈ S, ∀ j, (n₀ : E) * x j ∈ R := by
    intro x hx j
    obtain ⟨γ, hγ, k, rfl⟩ := hS x hx
    exact (hF γ hγ).2.1 k j
  set δ : ℝ := (K * T ^ (a - 1))⁻¹ with hδdef
  have hδ : 0 < δ := by positivity
  have hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ ‖rowMap ε A x - rowMap ε A y‖ := by
    intro x hx y hy hxy
    have h1 := one_le_mul_norm_rowMap R ε hprod A hA hT0.le γ₀ hr₀ hi₀ hy₀ (x - y)
      (sub_ne_zero.2 hxy) (fun j => by
        have := R.sub_mem (hSint x hx j) (hSint y hy j)
        simpa [mul_sub] using this) hn₀
    rw [rowMap_sub] at h1
    rw [hδdef, inv_le_iff_one_le_mul₀ (by positivity)]
    calc (1 : ℝ) ≤ _ := h1
      _ = _ := by rw [hK]; ring
  have hbd : ∀ x ∈ S, ‖rowMap ε A x‖ ≤ T := by
    intro x hx
    obtain ⟨γ, hγ, k, rfl⟩ := hS x hx
    exact (hF γ hγ).2.2 k
  have hpack := Formalism.SA.P.card_le_of_separated S (rowMap ε A) δ T hδ hT0.le hsep hbd
  have h2 : 1 + 2 * T / δ ≤ (1 + 2 * K) * T ^ (a + 1) := by
    have h3 : T * T ^ (a - 1) ≤ T ^ (a + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (Nat.sub_le _ _)) hT0.le
    have h4 : (1 : ℝ) ≤ T ^ (a + 1) := one_le_pow₀ hT
    have h5 : 2 * T / δ = 2 * K * (T * T ^ (a - 1)) := by
      rw [hδdef, div_inv_eq_mul]; ring
    rw [h5]
    nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * K)]
  have hSc : (S.card : ℝ) ≤ ((1 + 2 * K) * T ^ (a + 1)) ^ Module.finrank ℝ (ι → Fin a → ℂ) :=
    hpack.trans (pow_le_pow_left₀ (by positivity) h2 _)
  have hFS : F.card ≤ S.card ^ d := by
    calc F.card ≤ (Fintype.piFinset (fun _ : Fin d => S)).card := by
          refine Finset.card_le_card_of_injOn (fun γ k => γ k) ?_ ?_
          · intro γ hγ
            refine Fintype.mem_piFinset.2 fun k => ?_
            exact Finset.mem_biUnion.2 ⟨γ, hγ, Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩⟩
          · intro γ _ γ' _ h
            ext k j
            exact congrFun (congrFun h k) j
      _ = S.card ^ d := by simp
  calc (F.card : ℝ) ≤ (S.card : ℝ) ^ d := by exact_mod_cast hFS
    _ ≤ (((1 + 2 * K) * T ^ (a + 1)) ^ Module.finrank ℝ (ι → Fin a → ℂ)) ^ d :=
        pow_le_pow_left₀ (by positivity) hSc _
    _ = _ := by rw [pow_mul]
end GlobalTheory.CompanionTheory.Twist.FullRank
