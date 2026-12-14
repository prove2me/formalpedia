-- Prove2me | solution 1 for SymTensorNet.one_leg
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:39:32.587653+00:00
-- url     : https://prove2.me/submissions/4c5610ad-55b2-434b-b42a-0a0ebdbe139c

import Mathlib
import Definitions.hex_a3.hex_45.Def_SymTensorNet_SymmetricTensor

namespace P2M_e20e7bcb

open Matrix SymTensorNet

theorem inv_zero {G : Type*} [Group G] (C : IrrepCatalogue G) (z : C.Charge) (hz1 : C.dim z = 1)
    (hz : ∀ g : G, (C.rep z g : Matrix (Fin (C.dim z)) (Fin (C.dim z)) ℂ) = 1)
    (a : C.Charge) (ha : a ≠ z) (v : Fin (C.dim a) → ℂ)
    (hv : ∀ g : G, (C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ) *ᵥ v = v) : v = 0 := by
  by_contra hne
  obtain ⟨hpos, hirr⟩ := C.irrep a
  have hW := hirr (Submodule.span ℂ {v}) (by
    intro g w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [Matrix.mulVec_smul, hv g]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
  rcases hW with h | h
  · exact hne (Submodule.span_singleton_eq_bot.mp h)
  · have hdim : C.dim a = 1 := by
      have h1 := finrank_span_singleton (K := ℂ) hne
      rw [h, finrank_top, Module.finrank_fin_fun] at h1
      exact h1
    have : Subsingleton (Fin (C.dim a)) :=
      ⟨fun x y => Fin.ext (by have := x.isLt; have := y.isLt; omega)⟩
    have : Subsingleton (Fin (C.dim z)) :=
      ⟨fun x y => Fin.ext (by have := x.isLt; have := y.isLt; omega)⟩
    obtain ⟨i0⟩ : Nonempty (Fin (C.dim a)) := ⟨⟨0, by omega⟩⟩
    have hvi : v i0 ≠ 0 := by
      intro h0; apply hne; funext i; rw [Subsingleton.elim i i0]; exact h0
    have hrep : ∀ g, (C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ) = 1 := by
      intro g
      have hg := congrFun (hv g) i0
      simp only [Matrix.mulVec, dotProduct] at hg
      rw [Fintype.sum_subsingleton _ i0] at hg
      have h1 : (C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ) i0 i0 = 1 :=
        mul_right_cancel₀ hvi (hg.trans (one_mul _).symm)
      ext i j
      rw [Subsingleton.elim i i0, Subsingleton.elim j i0, h1, Matrix.one_apply_eq]
    apply C.inequiv a z ha
    refine ⟨Matrix.of (fun _ _ => 1), Matrix.of (fun _ _ => 1), ?_, ?_, ?_⟩
    · ext i j
      rw [Subsingleton.elim i j, Matrix.one_apply_eq]
      simp [Matrix.mul_apply, hz1]
    · ext i j
      rw [Subsingleton.elim i j, Matrix.one_apply_eq]
      simp [Matrix.mul_apply, hdim]
    · intro g
      rw [hrep g, hz g, Matrix.one_mul, Matrix.mul_one]

theorem inv_zero' {G : Type*} [Group G] (C : IrrepCatalogue G) (z : C.Charge) (hz1 : C.dim z = 1)
    (hz : ∀ g : G, (C.rep z g : Matrix (Fin (C.dim z)) (Fin (C.dim z)) ℂ) = 1)
    (d : Dir) (a : C.Charge) (ha : a ≠ z) (v : Fin (C.dim a) → ℂ)
    (hv : ∀ g : G, legRep C d a g *ᵥ v = v) : v = 0 := by
  cases d with
  | out => exact inv_zero C z hz1 hz a ha v hv
  | inc =>
    have hs : star v = 0 := by
      apply inv_zero C z hz1 hz a ha (star v)
      intro g
      have hg := hv g
      funext m
      have := congrArg star (congrFun hg m)
      simp only [legRep, Matrix.mulVec, dotProduct, Matrix.map_apply, star_sum, star_mul',
        star_star] at this
      simp only [Matrix.mulVec, dotProduct, Pi.star_apply]
      rw [← this]
    funext m
    have := congrFun hs m
    simpa using this

theorem sum_eq {G : Type*} [Group G] (C : IrrepCatalogue G) (d : Dir) {D : Type*} [Fintype D]
    [DecidableEq D] (chg : D → C.Charge)
    (T : ((s : Unit) → LegIdx C (Deg := fun _ => D) (fun _ => chg) s) → ℂ) (g : G) (α : D)
    (m : Fin (C.dim (chg α))) :
    ∑ j : (s : Unit) → LegIdx C (Deg := fun _ => D) (fun _ => chg) s,
      (∏ s, legMatrix C (fun _ => d) (Deg := fun _ => D) (fun _ => chg) s g ⟨α, m⟩ (j s)) * T j
      = (legRep C d (chg α) g *ᵥ fun n => T (fun _ => ⟨α, n⟩)) m := by
  rw [Fintype.sum_equiv (Equiv.funUnique Unit (Σ β : D, Fin (C.dim (chg β)))) _
    (fun x => legMatrix C (fun _ => d) (Deg := fun _ => D) (fun _ => chg) () g ⟨α, m⟩ x *
      T (fun _ => x))
    (fun j => by
      simp only [Fintype.prod_unique, Equiv.funUnique_apply]
      try rfl)]
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single α]
  · simp only [Matrix.mulVec, dotProduct, legMatrix]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Matrix.blockDiagonal'_apply_eq]
  · intro b _ hb
    refine Finset.sum_eq_zero (fun n _ => ?_)
    simp only [legMatrix]
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hb), zero_mul]
  · intro h; exact absurd (Finset.mem_univ α) h

theorem key {G : Type*} [Group G] (C : IrrepCatalogue G) (z : C.Charge)
    (hz : ∀ g : G, (C.rep z g : Matrix (Fin (C.dim z)) (Fin (C.dim z)) ℂ) = 1) (d : Dir) (g : G) :
    ∀ a : C.Charge, a = z → ∀ v : Fin (C.dim a) → ℂ, legRep C d a g *ᵥ v = v := by
  rintro a rfl v
  cases d <;> simp [legRep, hz]

end P2M_e20e7bcb

open SymTensorNet

universe u v w

open Matrix

/-- **One leg: only the trivial charge is relevant.** Let `C` be a catalogue of irreps of `G` with
a trivial charge `0` (`dim 0 = 1`, `U⁰_g = 1`). A tensor `T` with a single leg, of either
direction, is symmetric if and only if it vanishes on every index `(α, m)` whose charge is not
`0`. So the index of a one-leg symmetric tensor is `i = α₀`, a label of the degeneracy space of
the trivial irrep, and every vector of that degeneracy space is allowed.

arXiv:0907.2994v2, p.2, "One leg".

**Formalization Note** The single leg is the leg set `Unit`; `G` is a bare group. -/
theorem solution {G : Type u} [Group G] (C : IrrepCatalogue.{u, v} G) (z : C.Charge) (hz1 : C.dim z = 1) (hz : ∀ g : G, (C.rep z g : Matrix (Fin (C.dim z)) (Fin (C.dim z)) ℂ) = 1) (d : Dir) {D : Type w} [Fintype D] [DecidableEq D] (chg : D → C.Charge) (T : ((s : Unit) → LegIdx C (Deg := fun _ => D) (fun _ => chg) s) → ℂ) : IsSymmetric C (fun _ => d) (Deg := fun _ => D) (fun _ => chg) T ↔ ∀ i : (s : Unit) → LegIdx C (Deg := fun _ => D) (fun _ => chg) s, chg (i ()).1 ≠ z → T i = 0 := by
  constructor
  · intro h i hi
    obtain ⟨x, rfl⟩ : ∃ x : (Σ β : D, Fin (C.dim (chg β))), i = fun _ => x := ⟨i (), rfl⟩
    obtain ⟨α, m⟩ := x
    have hv : ∀ g, legRep C d (chg α) g *ᵥ (fun n => T (fun _ => ⟨α, n⟩)) =
        (fun n => T (fun _ => ⟨α, n⟩)) := by
      intro g
      funext n
      rw [← P2M_e20e7bcb.sum_eq C d chg T g α n]
      exact h g (fun _ => ⟨α, n⟩)
    exact congrFun (P2M_e20e7bcb.inv_zero' C z hz1 hz d (chg α) hi _ hv) m
  · intro h g i
    obtain ⟨x, rfl⟩ : ∃ x : (Σ β : D, Fin (C.dim (chg β))), i = fun _ => x := ⟨i (), rfl⟩
    obtain ⟨α, m⟩ := x
    rw [P2M_e20e7bcb.sum_eq C d chg T g α m]
    by_cases hc : chg α = z
    · rw [P2M_e20e7bcb.key C z hz d g (chg α) hc]
    · have hT : ∀ n, T (fun _ => ⟨α, n⟩) = 0 := fun n => h (fun _ => ⟨α, n⟩) hc
      simp [Matrix.mulVec, dotProduct, hT]
