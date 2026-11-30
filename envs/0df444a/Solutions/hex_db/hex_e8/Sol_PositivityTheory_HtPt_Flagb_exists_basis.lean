-- Prove2me | solution 1 for PositivityTheory.HtPt.Flagb.exists_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:06:58.228996+00:00
-- url     : https://prove2.me/submissions/5a4f4d28-6193-4f44-bab7-9434ce3217eb

import Mathlib
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_cb.hex_30.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbAlg
import Theorems.hex_4f.hex_2b.Thm_PositivityTheory_HtPt_Flagb_one_mem_of_max
import Theorems.hex_5f.hex_94.Thm_PositivityTheory_HtPt_Flagb_map_smul_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Flagb
open GlobalTheory.CompanionTheory.Ar
variable {A Ω W : Type} [CommRing A] [Field Ω] [Algebra A Ω] [AddCommGroup W] [Module Ω W] [Module A W]
  [IsScalarTower A Ω W]
namespace PositivityTheory.HtPt.Flagb
theorem _root_.solution (hinj : Function.Injective (algebraMap A Ω)) (N : Submodule A W) {r : ℕ}
    (φ : Fin r → W →ₗ[Ω] Ω) (t : Fin r → Ω) (ht : ∀ i, t i ≠ 0)
    (hφ : ∀ w ∈ N, (∀ j, φ j w = 0) → w = 0)
    (ha : ∀ m : Ideal A, m.IsMaximal → ∀ i, ∃ s ∉ m, ∃ n ∈ N, (∀ j < i, φ j n = 0) ∧ φ i n = algebraMap A Ω s * t i)
    (hb : ∀ m : Ideal A, m.IsMaximal → ∀ i, ∀ n ∈ N, (∀ j < i, φ j n = 0) →
      ∃ s ∉ m, ∃ a : A, algebraMap A Ω s * φ i n = algebraMap A Ω a * t i) :
    ∃ b : Module.Basis (Fin r) A N, ∀ i, (∀ j < i, φ j (b i) = 0) ∧ φ i (b i) = t i := by
  have h1 : ∀ i, ∃ n ∈ N, (∀ j < i, φ j n = 0) ∧ φ i n = t i := by
    intro i
    let I : Ideal A :=
      { carrier := {s | ∃ n ∈ N, (∀ j < i, φ j n = 0) ∧ φ i n = algebraMap A Ω s * t i}
        add_mem' := by
          rintro a b ⟨n, hn, h0, h⟩ ⟨n', hn', h0', h'⟩
          refine ⟨n + n', N.add_mem hn hn', fun j hj => by rw [map_add, h0 j hj, h0' j hj, add_zero], ?_⟩
          rw [map_add, map_add, h, h', add_mul]
        zero_mem' := ⟨0, N.zero_mem, fun j _ => map_zero _, by simp⟩
        smul_mem' := by
          rintro c a ⟨n, hn, h0, h⟩
          refine ⟨c • n, N.smul_mem c hn, fun j hj => by rw [map_smul_alg, h0 j hj, mul_zero], ?_⟩
          rw [map_smul_alg, h, smul_eq_mul, map_mul, mul_assoc] }
    have := one_mem_of_max I fun m hm => by
      obtain ⟨s, hs, h⟩ := ha m hm i
      exact ⟨s, h, hs⟩
    obtain ⟨n, hn, h0, h⟩ := this
    exact ⟨n, hn, h0, by simpa using h⟩
  have h2 : ∀ i, ∀ n ∈ N, (∀ j < i, φ j n = 0) → ∃ a : A, φ i n = algebraMap A Ω a * t i := by
    intro i n hn h0
    let I : Ideal A :=
      { carrier := {s | ∃ a : A, algebraMap A Ω s * φ i n = algebraMap A Ω a * t i}
        add_mem' := by
          rintro a b ⟨x, h⟩ ⟨y, h'⟩
          exact ⟨x + y, by rw [map_add, map_add, add_mul, add_mul, h, h']⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro c a ⟨x, h⟩
          exact ⟨c * x, by rw [smul_eq_mul, map_mul, map_mul, mul_assoc, h, mul_assoc]⟩ }
    have := one_mem_of_max I fun m hm => by
      obtain ⟨s, hs, h⟩ := hb m hm i n hn h0
      exact ⟨s, h, hs⟩
    obtain ⟨a, h⟩ := this
    exact ⟨a, by simpa using h⟩
  choose n hn hn0 hnt using h1
  let n' : Fin r → N := fun i => ⟨n i, hn i⟩
  have hli : LinearIndependent A n' := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg' : ∑ j, g j • n j = 0 := by simpa [n'] using congrArg Subtype.val hg
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      have := congrArg (φ i) hg'
      rw [map_sum, map_zero, Finset.sum_eq_single i] at this
      · rw [map_smul_alg, hnt] at this
        exact hinj (by rw [map_zero]; exact (mul_eq_zero.1 this).resolve_right (ht i))
      · intro j _ hj
        rcases lt_or_gt_of_ne hj with h | h
        · rw [ih j h, zero_smul, map_zero]
        · rw [map_smul_alg, hn0 j i h, mul_zero]
      · simp
  have hsp : ∀ k : ℕ, ∀ x : N, (∀ j : Fin r, (j : ℕ) + k < r → φ j x = 0) → x ∈ Submodule.span A (Set.range n') := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have : x = 0 := Subtype.ext (hφ x x.2 fun j => hx j (by simp))
      rw [this]; exact Submodule.zero_mem _
    | succ k ih =>
      intro x hx
      by_cases hk : k < r
      · let i : Fin r := ⟨r - k - 1, by omega⟩
        have hi : (i : ℕ) = r - k - 1 := rfl
        have h0 : ∀ j < i, φ j x = 0 := fun j hj => hx j (by have : (j : ℕ) < i := hj; omega)
        obtain ⟨a, ha⟩ := h2 i x x.2 h0
        have := ih (x - a • n' i) fun j hj => by
          have hji : j ≤ i := by show (j : ℕ) ≤ i; omega
          show φ j ((x : W) - a • n i) = 0
          rw [map_sub, map_smul_alg]
          rcases hji.lt_or_eq with h | h
          · rw [h0 j h, hn0 i j h, mul_zero, sub_zero]
          · rw [h, ha, hnt, sub_self]
        have h3 := Submodule.add_mem _ this (Submodule.smul_mem _ a (Submodule.subset_span ⟨i, rfl⟩ :
          n' i ∈ Submodule.span A (Set.range n')))
        rwa [sub_add_cancel] at h3
      · exact ih x fun j hj => by omega
  refine ⟨Module.Basis.mk hli fun x _ => hsp r x fun j hj => by omega, fun i => ?_⟩
  rw [Module.Basis.mk_apply]
  exact ⟨hn0 i, hnt i⟩
end PositivityTheory.HtPt.Flagb
