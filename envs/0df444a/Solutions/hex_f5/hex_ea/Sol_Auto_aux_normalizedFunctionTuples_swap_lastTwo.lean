-- Prove2me | solution 1 for Auto.aux_normalizedFunctionTuples_swap_lastTwo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:10:48.880136+00:00
-- url     : https://prove2.me/submissions/f0a2aa4b-1ee8-4f3e-9fdf-d1abad1388ce

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) (hn : 2 ≤ n)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF : F ∈ normalizedFunctionTuples n) :
    (fun i => F (Equiv.swap (⟨n - 2, by omega⟩ : Fin n)
      (⟨n - 1, by omega⟩ : Fin n) i)) ∈
      normalizedFunctionTuples n := by
  classical
  let a : Fin n := ⟨n - 2, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have hab : (2 ^ (a.1 + min (n - a.1) 2) : ℕ) =
      2 ^ (b.1 + min (n - b.1) 2) := by
    dsimp [a, b]
    rw [Nat.sub_sub_self hn, Nat.sub_sub_self (by omega : 1 ≤ n)]
    norm_num
    rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  simp only [normalizedFunctionTuples, Set.mem_ofPred_eq] at hF ⊢
  change ∀ i : Fin n,
    eLpNorm (F (Equiv.swap a b i))
      ((2 ^ (i.1 + min (n - i.1) 2) : ℕ) : ℝ≥0∞) volume = 1
  intro i
  by_cases hia : i = a
  · subst i
    rw [Equiv.swap_apply_left, hab]
    exact hF b
  by_cases hib : i = b
  · subst i
    rw [Equiv.swap_apply_right, ← hab]
    exact hF a
  rw [Equiv.swap_apply_of_ne_of_ne hia hib]
  exact hF i
end Auto
