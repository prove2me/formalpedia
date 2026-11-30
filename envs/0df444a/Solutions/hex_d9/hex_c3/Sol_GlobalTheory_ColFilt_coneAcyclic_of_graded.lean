-- Prove2me | solution 1 for GlobalTheory.ColFilt.coneAcyclic_of_graded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:09:33.787829+00:00
-- url     : https://prove2.me/submissions/35dc765d-66a8-40ce-9386-d43e7fb29daa

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.ColFilt
variable {A B : ℤ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
variable {GA GB : ℤ → ℤ → Type*} [∀ p n, AddCommGroup (GA p n)] [∀ p n, AddCommGroup (GB p n)]
  {dA : ∀ n m, A n →+ A m} {gA : ∀ p n m, GA p n →+ GA p m} {FA : ℤ → ∀ n, AddSubgroup (A n)}
  {rA : ∀ p n m, n + p = m → (A n →+ GA p m)}
  {dB : ∀ n m, B n →+ B m} {gB : ∀ p n m, GB p n →+ GB p m} {FB : ℤ → ∀ n, AddSubgroup (B n)}
  {rB : ∀ p n m, n + p = m → (B n →+ GB p m)}
namespace GlobalTheory.ColFilt
theorem _root_.solution (hA : IsFilt dA gA FA rA) (hB : IsFilt dB gB FB rB) (Φ : ∀ n, A n →+ B n)
    (hd : ∀ n m, n + 1 = m → ∀ x, Φ m (dA n m x) = dB n m (Φ n x))
    (hF : ∀ p n, ∀ x ∈ FA p n, Φ n x ∈ FB p n) (Ψ : ∀ p m, GA p m →+ GB p m)
    (hΨ : ∀ p n m (h : n + p = m), ∀ x ∈ FA p n, Ψ p m (rA p n m h x) = rB p n m h (Φ n x))
    (hc : ∀ p ≤ 0, ConeAcyclic (gA p) (gB p) (Ψ p)) : ConeAcyclic dA dB Φ := by
  intro n₀ n₁ n₂ n₃ h₀ h₁ h₂
  obtain ⟨N, hN⟩ := hA.bot n₂
  obtain ⟨N', hN'⟩ := hB.bot n₁
  have main : ∀ p, min (min N N') 0 ≤ p → p ≤ 0 → ∀ x ∈ FA p n₂, ∀ y ∈ FB p n₁,
      dA n₂ n₃ x = 0 → Φ n₂ x = dB n₁ n₂ y → ∃ (v : A n₁) (w : B n₀), x = dA n₁ n₂ v ∧ y = Φ n₁ v + dB n₀ n₁ w := by
    intro p hp
    induction p, hp using Int.le_induction with
    | base =>
      intro _ x hx y hy _ _
      refine ⟨0, 0, ?_, ?_⟩
      · simpa using hN x (hA.mono _ _ _ (by omega) hx)
      · simpa using hN' y (hB.mono _ _ _ (by omega) hy)
    | succ p _ ih =>
      intro hp0 x hx y hy hdx hxy
      obtain ⟨v', w', hv, hw⟩ := hc (p + 1) hp0 (n₀ + (p + 1)) (n₁ + (p + 1)) (n₂ + (p + 1)) (n₃ + (p + 1))
        (by omega) (by omega) (by omega) (rA _ _ _ rfl x) (rB _ _ _ rfl y)
        (by rw [← hA.rd _ _ n₃ _ _ rfl rfl h₂ x hx, hdx, map_zero])
        (by rw [hΨ _ _ _ _ _ hx, hxy, hB.rd _ _ _ _ _ rfl rfl h₁ y hy])
      obtain ⟨v, hvF, rfl⟩ := hA.surj _ n₁ _ rfl v'
      obtain ⟨w, hwF, rfl⟩ := hB.surj _ n₀ _ rfl w'
      have hx' : x - dA n₁ n₂ v ∈ FA p n₂ := by
        have := (hA.ker _ _ _ rfl _ (sub_mem hx (hA.dF _ _ _ h₁ _ hvF))).1
          (by rw [map_sub, hA.rd _ _ _ _ _ rfl rfl h₁ v hvF, ← hv, sub_self])
        rwa [add_sub_cancel_right] at this
      have hy' : y - (Φ n₁ v + dB n₀ n₁ w) ∈ FB p n₁ := by
        have := (hB.ker _ _ _ rfl _ (sub_mem hy (add_mem (hF _ _ _ hvF) (hB.dF _ _ _ h₀ _ hwF)))).1
          (by rw [map_sub, map_add, hB.rd _ _ _ _ _ rfl rfl h₀ w hwF, ← hΨ _ _ _ _ _ hvF, ← hw, sub_self])
        rwa [add_sub_cancel_right] at this
      obtain ⟨v₂, w₂, e₁, e₂⟩ := ih (by omega) _ hx' _ hy'
        (by rw [map_sub, hdx, hA.dd, sub_self])
        (by rw [map_sub, map_sub, map_add, hB.dd, add_zero, hxy, hd _ _ h₁])
      refine ⟨v + v₂, w + w₂, ?_, ?_⟩
      · rw [map_add, ← e₁]; abel
      · rw [map_add, map_add, add_add_add_comm, ← e₂]; abel
  intro x y
  exact main 0 (min_le_right _ _) le_rfl x (hA.top _ _) y (hB.top _ _)
end GlobalTheory.ColFilt
