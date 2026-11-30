-- Prove2me | solution 1 for GlobalTheory.SectionRingIso.alg_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:13:49.270104+00:00
-- url     : https://prove2.me/submissions/29d06b9d-9245-4af6-bffb-e6fb03a429f2

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_1c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRing
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.SectionRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
variable {X X' Y Z : Scheme.{0}}
private theorem exists_add_index_of_mul_closed {T : Type} [CommRing T] {S : ℕ → Type} (A B : ∀ n : ℕ, 1 ≤ n → S n → T)
    (hm : ∀ (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (a : S n) (b : S m), ∃ d : S (n + m),
      A (n + m) (hn.trans (Nat.le_add_right n m)) d = A n hn a * A m hm b ∧
      B (n + m) (hn.trans (Nat.le_add_right n m)) d = B n hn a * B m hm b) {N M : ℕ} {x y x' y' : T}
    (h : ∃ (hN : 1 ≤ N) (e : S N), A N hN e = x ∧ B N hN e = y)
    (h' : ∃ (hM : 1 ≤ M) (e : S M), A M hM e = x' ∧ B M hM e = y') :
    ∃ (hNM : 1 ≤ N + M) (e : S (N + M)), A (N + M) hNM e = x * x' ∧ B (N + M) hNM e = y * y' := by
  obtain ⟨hN, e, rfl, rfl⟩ := h
  obtain ⟨hM, e', rfl, rfl⟩ := h'
  obtain ⟨d, hd1, hd2⟩ := hm N M hN hM e e'
  exact ⟨_, d, hd1, hd2⟩
private theorem exists_mul_index_pow_of_mul_closed {T : Type} [CommRing T] {S : ℕ → Type} (A B : ∀ n : ℕ, 1 ≤ n → S n → T)
    (hm : ∀ (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (a : S n) (b : S m), ∃ d : S (n + m),
      A (n + m) (hn.trans (Nat.le_add_right n m)) d = A n hn a * A m hm b ∧
      B (n + m) (hn.trans (Nat.le_add_right n m)) d = B n hn a * B m hm b) {N : ℕ} {x y : T}
    (h : ∃ (hN : 1 ≤ N) (e : S N), A N hN e = x ∧ B N hN e = y) (p : ℕ) (hp : 1 ≤ p) :
    ∃ (h1 : 1 ≤ N * p) (e : S (N * p)), A (N * p) h1 e = x ^ p ∧ B (N * p) h1 e = y ^ p := by
  induction p, hp using Nat.le_induction with
  | base => rw [Nat.mul_one]; simpa only [pow_one] using h
  | succ p hp ih =>
    rw [Nat.mul_succ, pow_succ, pow_succ]
    exact exists_add_index_of_mul_closed A B hm ih h
end GlobalTheory.SectionRingIso
end
end

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SectionRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
variable {X X' Y Z : Scheme.{0}}
namespace GlobalTheory.SectionRingIso
theorem _root_.solution {T : Type} [CommRing T] {S : ℕ → Type} (A B : ∀ n : ℕ, 1 ≤ n → S n → T)
    (hm : ∀ (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (a : S n) (b : S m), ∃ d : S (n + m),
      A (n + m) (hn.trans (Nat.le_add_right n m)) d = A n hn a * A m hm b ∧
      B (n + m) (hn.trans (Nat.le_add_right n m)) d = B n hn a * B m hm b)
    (hc : ∀ (n : ℕ) (hn : 1 ≤ n) (a b : S n), IsUnit (B n hn b) → A n hn a * B n hn b = A n hn b * B n hn a)
    {n : ℕ} (hn : 1 ≤ n) (a : S n) (b : S (n + 1)) (ua : IsUnit (A n hn a))
    (ub : IsUnit (B (n + 1) (Nat.le_add_left 1 n) b)) (u : T) :
    (∀ (k : ℕ) (hk : 1 ≤ k) (s : S k), A k hk s = u ^ k * B k hk s) ↔
      u * (A n hn a * B (n + 1) (Nat.le_add_left 1 n) b) = A (n + 1) (Nat.le_add_left 1 n) b * B n hn a := by
  have Ra : ∃ (h1 : 1 ≤ n) (e : S n), A n h1 e = A n hn a ∧ B n h1 e = B n hn a := ⟨hn, a, rfl, rfl⟩
  have Rb : ∃ (h1 : 1 ≤ n + 1) (e : S (n + 1)), A (n + 1) h1 e = A (n + 1) (Nat.le_add_left 1 n) b ∧
      B (n + 1) h1 e = B (n + 1) (Nat.le_add_left 1 n) b := ⟨_, b, rfl, rfl⟩
  generalize A n hn a = x at Ra ua ⊢
  generalize B n hn a = y at Ra ⊢
  generalize A (n + 1) (Nat.le_add_left 1 n) b = x' at Rb ⊢
  generalize B (n + 1) (Nat.le_add_left 1 n) b = y' at Rb ub ⊢
  constructor
  · intro H
    obtain ⟨h1, e, hx, hy⟩ := Ra
    obtain ⟨h1', e', hx', hy'⟩ := Rb
    rw [← hx, ← hy, ← hx', ← hy', H n h1 e, H (n + 1) h1' e']
    ring
  · intro H k hk s

    have P1 := exists_mul_index_pow_of_mul_closed A B hm Ra (n + 1) (by omega)
    have P2 := exists_mul_index_pow_of_mul_closed A B hm Rb n hn
    rw [Nat.mul_comm (n + 1) n] at P2
    obtain ⟨h1, e1, hA1, hB1⟩ := P1
    obtain ⟨h2, e2, hA2, hB2⟩ := P2
    have C := hc _ h1 e1 e2 (by rw [hB2]; exact ub.pow n)
    rw [hA1, hB1, hA2, hB2] at C
    have hn0 : n ≠ 0 := by omega
    have uy : IsUnit y := by
      have : IsUnit (x' ^ n * y ^ (n + 1)) := C ▸ (ua.pow _).mul (ub.pow _)
      exact (isUnit_pow_iff (Nat.succ_ne_zero n)).1 (IsUnit.mul_iff.1 this).2
    have hA : x = u ^ n * y := by
      apply ((ua.mul ub).pow n).mul_left_cancel
      have H' : (u * (x * y')) ^ n = (x' * y) ^ n := by rw [H]
      linear_combination C - y * H'
    have hB : x' = u ^ (n + 1) * y' := by
      apply uy.mul_left_cancel
      linear_combination (-1 : T) * H + u * y' * hA
    have hu : IsUnit u := by
      have : IsUnit (u ^ n * y) := hA ▸ ua
      exact (isUnit_pow_iff hn0).1 (IsUnit.mul_iff.1 this).1
    have Rs : ∃ (h1 : 1 ≤ k) (e : S k), A k h1 e = A k hk s ∧ B k h1 e = B k hk s := ⟨hk, s, rfl, rfl⟩
    have P3 := exists_add_index_of_mul_closed A B hm Rs (exists_mul_index_pow_of_mul_closed A B hm Ra k hk)
    have P4 := exists_mul_index_pow_of_mul_closed A B hm Rb k hk
    rw [show k + n * k = (n + 1) * k by ring] at P3
    obtain ⟨h3, e3, hA3, hB3⟩ := P3
    obtain ⟨h4, e4, hA4, hB4⟩ := P4
    have C2 := hc _ h3 e3 e4 (by rw [hB4]; exact ub.pow k)
    rw [hA3, hB3, hA4, hB4, hA, hB] at C2
    apply (((hu.pow (n * k)).mul (uy.pow k)).mul (ub.pow k)).mul_left_cancel
    linear_combination C2
end GlobalTheory.SectionRingIso
