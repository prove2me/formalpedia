-- Prove2me | solution 1 for GlobalTheory.FiniteOrders.card_unitaryGroup_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:53:13.290241+00:00
-- url     : https://prove2.me/submissions/4a1efee1-ea6f-4841-83e3-a5b01f5a84fa

import Mathlib
import Definitions.hex_f0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMulMulConjTransposeEqOne
import Theorems.hex_9b.hex_75.Thm_GlobalTheory_FiniteOrders_card_apply_self_eq_one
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
private theorem card_frames_succ [Finite V] (hh : ∀ x y, h y x = star (h x y)) (n : ℕ) :
    Nat.card {s : Fin (n + 1) → V // IsOrthonormal h s} =
      Nat.card (Σ v : {v : V // h v v = 1},
        {s : Fin n → perp h v // IsOrthonormal (res h v) s}) := by
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun p => ⟨_, isOrthonormal_cons hh p.1.2 p.2.2⟩)
    ⟨?_, ?_⟩)
  · rintro ⟨⟨v, hv⟩, s, hs⟩ ⟨⟨v', hv'⟩, s', hs'⟩ e
    have e' : (Fin.cons v fun i => (s i : V) : Fin (n + 1) → V) =
      Fin.cons v' fun i => (s' i : V) := congrArg Subtype.val e
    obtain ⟨rfl, e2⟩ := Fin.cons_injective2.eq_iff.1 e'
    obtain rfl : s = s' := funext fun i => Subtype.ext (congrFun e2 i)
    rfl
  · rintro ⟨s, hs⟩
    refine ⟨⟨⟨s 0, by simpa using hs 0 0⟩, fun i => ⟨s i.succ, ?_⟩, fun i j => ?_⟩,
      Subtype.ext (Fin.cons_self_tail s)⟩
    · simpa using hs i.succ 0
    · simpa using hs i.succ j.succ
end
universe u
private theorem card_frames [Finite K] {q : ℕ} (hq : Nat.card K = q ^ 2)
    (hs : ∃ a : K, star a ≠ a) (n : ℕ) :
    ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (h : V →ₗ[K] V →ₗ⋆[K] K), (∀ x y, h y x = star (h x y)) →
      (∀ x, (∀ y, h x y = 0) → x = 0) → finrank K V = n →
      (Nat.card {s : Fin n → V // IsOrthonormal h s} : ℤ) =
        ∏ i ∈ Finset.range n, (q : ℤ) ^ i * (q ^ (i + 1) - (-1) ^ (i + 1)) := by
  induction n with
  | zero =>
    intro V _ _ _ h _ _ _
    have : Unique {s : Fin 0 → V // IsOrthonormal h s} :=
      uniqueOfSubsingleton ⟨0, fun i => i.elim0⟩
    simp
  | succ n ih =>
    intro V _ _ _ h hh hnd hn
    classical
    have : Finite V := Module.finite_of_finite K
    have := Fintype.ofFinite {v : V // h v v = 1}
    rw [card_frames_succ hh, Nat.card_sigma, Finset.prod_range_succ,
      ← card_apply_self_eq_one hq hs hh hnd hn]
    push_cast
    rw [Finset.sum_congr rfl fun (v : {v : V // h v v = 1}) _ => ih (perp h v) (res h v)
      (fun x y => hh x y) (res_nondeg hh hnd v.2) (finrank_perp v.2 hn)]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card, mul_comm]
end Frames
section Groups
variable {K : Type*} [Field K] [StarRing K]
private theorem gramForm_apply {ι : Type*} [Fintype ι] (H : Matrix ι ι K) (x y : ι → K) :
    gramForm H x y = ∑ i, ∑ j, x i * H i j * star (y j) := by
  simp [gramForm, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
private theorem gramForm_herm {ι : Type*} [Fintype ι] {H : Matrix ι ι K} (hH : H.IsHermitian)
    (x y : ι → K) : gramForm H y x = star (gramForm H x y) := by
  rw [gramForm_apply, gramForm_apply, Finset.sum_comm]
  simp only [star_sum, star_mul', star_star, hH.apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
private theorem gramForm_nondeg {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι K}
    (hH : H.det ≠ 0) (x : ι → K) (hx : ∀ y, gramForm H x y = 0) : x = 0 := by
  apply Matrix.eq_zero_of_vecMul_eq_zero hH
  funext j
  have := hx (Pi.single j 1)
  simpa [gramForm_apply, Pi.single_apply, apply_ite, Matrix.vecMul, dotProduct] using this
private theorem isOrthonormal_gramForm_iff {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (H : Matrix ι ι K) (P : Matrix κ ι K) :
    IsOrthonormal (gramForm H) (fun i => P i) ↔ P * H * P.conjTranspose = 1 := by
  rw [← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [gramForm_apply, Finset.sum_comm, Matrix.one_apply]
  simp [Matrix.mul_apply, Finset.sum_mul]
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
namespace GlobalTheory.FiniteOrders
theorem _root_.solution [Finite K] {q : ℕ} (hq : Nat.card K = q ^ 2)
    (hs : ∃ a : K, star a ≠ a) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (Nat.card (Matrix.unitaryGroup ι K) : ℤ) =
      ∏ i ∈ Finset.range (Fintype.card ι), (q : ℤ) ^ i * (q ^ (i + 1) - (-1) ^ (i + 1)) := by
  rw [← card_frames hq hs (Fintype.card ι) (ι → K) (gramForm 1)
    (gramForm_herm Matrix.isHermitian_one) (gramForm_nondeg (by simp)) (by simp)]
  congr 1
  let e := Fintype.equivFin ι
  refine Nat.card_congr (Equiv.subtypeEquiv
    (Matrix.of.symm.trans (Equiv.arrowCongr e (Equiv.refl _))) fun A => ?_)
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have := isOrthonormal_gramForm_iff (1 : Matrix ι ι K) A
  rw [Matrix.mul_one] at this
  rw [← this]
  constructor
  · intro h i j
    have := h (e.symm i) (e.symm j)
    simp only [EmbeddingLike.apply_eq_iff_eq] at this
    exact this
  · intro h i j
    have := h (e i) (e j)
    simp only [EmbeddingLike.apply_eq_iff_eq, Equiv.trans_apply, Equiv.arrowCongr_apply,
      Function.comp_apply, Equiv.symm_apply_apply, Equiv.coe_refl, id] at this
    exact this
end GlobalTheory.FiniteOrders
