-- Prove2me | solution 1 for GlobalTheory.FiniteOrders.exists_orthonormal_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:54:58.673527+00:00
-- url     : https://prove2.me/submissions/0746aad5-05bc-4616-a349-d55a3bbd8df9

import Mathlib
import Definitions.hex_f0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMulMulConjTransposeEqOne
import Theorems.hex_ea.hex_e6.Thm_GlobalTheory_FiniteOrders_IsOrthonormal_linearIndependent
import Theorems.hex_28.hex_1f.Thm_GlobalTheory_FiniteOrders_exists_apply_self_eq_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Module
namespace GlobalTheory.FiniteOrders
section Field
variable {K : Type*} [Field K] [StarRing K]
end Field
section Sphere
variable {K : Type*} [Field K] [StarRing K]
end Sphere
section Frames
variable {K : Type*} [Field K] [StarRing K]
section
variable {V : Type*} [AddCommGroup V] [Module K V] {h : V →ₗ[K] V →ₗ⋆[K] K}
private theorem finrank_perp [FiniteDimensional K V] {v : V} (hv : h v v = 1) {n : ℕ}
    (hn : finrank K V = n + 1) : finrank K (perp h v) = n := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (h.flip v)
  have h2 : LinearMap.range (h.flip v) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    exact ⟨c • v, by simp [hv]⟩
  rw [h2, finrank_top, finrank_self, hn] at h1
  change finrank K (LinearMap.ker (h.flip v)) = n
  omega
private theorem res_nondeg (hh : ∀ x y, h y x = star (h x y))
    (hnd : ∀ x, (∀ y, h x y = 0) → x = 0) {v : V} (hv : h v v = 1) (x : perp h v)
    (hx : ∀ y, res h v x y = 0) : x = 0 := by
  apply Subtype.ext
  apply hnd
  intro y
  have h1 := hx ⟨y - h y v • v, by simp [hv]⟩
  have h2 : h x v = 0 := x.2
  simpa [LinearMap.map_smulₛₗ, h2] using h1
private theorem isOrthonormal_cons (hh : ∀ x y, h y x = star (h x y)) {v : V} (hv : h v v = 1)
    {n : ℕ} {s : Fin n → perp h v} (hs : IsOrthonormal (res h v) s) :
    IsOrthonormal h (Fin.cons v fun i => (s i : V) : Fin (n + 1) → V) := by
  have h0 : ∀ i, h (s i) v = 0 := fun i => (s i).2
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [hv]
  · simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hh, h0, star_zero, if_neg (Fin.succ_ne_zero j).symm]
  · simp [h0]
  · simpa using hs i j
end
universe u
private theorem exists_frame [Finite K] (hs : ∃ a : K, star a ≠ a) (n : ℕ) :
    ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (h : V →ₗ[K] V →ₗ⋆[K] K), (∀ x y, h y x = star (h x y)) →
      (∀ x, (∀ y, h x y = 0) → x = 0) → finrank K V = n →
      ∃ s : Fin n → V, IsOrthonormal h s := by
  induction n with
  | zero => intro V _ _ _ h _ _ _; exact ⟨0, fun i => i.elim0⟩
  | succ n ih =>
    intro V _ _ _ h hh hnd hn
    have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hn
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    obtain ⟨y, hy⟩ : ∃ y, h x y ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hx (hnd x hne)
    obtain ⟨v, hv⟩ := exists_apply_self_eq_one hs hh hy
    obtain ⟨s, hs⟩ := ih (perp h v) (res h v) (fun x y => hh x y) (res_nondeg hh hnd hv)
      (finrank_perp hv hn)
    exact ⟨_, isOrthonormal_cons hh hv hs⟩
end Frames
section Groups
variable {K : Type*} [Field K] [StarRing K]
section Abstract
variable {V : Type*} [AddCommGroup V] [Module K V] {h : V →ₗ[K] V →ₗ⋆[K] K}
end Abstract
end Groups
section Linear
variable {F : Type*} [Field F] [Finite F]
end Linear
section Frobenius
end Frobenius
end GlobalTheory.FiniteOrders
end

set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.FiniteOrders
variable {K : Type*} [Field K] [StarRing K]
universe u
namespace GlobalTheory.FiniteOrders
theorem _root_.solution [Finite K] (hs : ∃ a : K, star a ≠ a)
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : ∀ x y, h y x = star (h x y))
    (hnd : ∀ x, (∀ y, h x y = 0) → x = 0) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = finrank K V) : ∃ b : Basis ι K V, IsOrthonormal h b := by
  obtain ⟨s, hs⟩ := exists_frame hs _ V h hh hnd rfl
  let e : ι ≃ Fin (finrank K V) := Fintype.equivFinOfCardEq hι
  have hs' : IsOrthonormal h (s ∘ e) := fun i j => by
    simpa using hs (e i) (e j)
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' _ hs'.linearIndependent hι, ?_⟩
  simpa using hs'
end GlobalTheory.FiniteOrders
