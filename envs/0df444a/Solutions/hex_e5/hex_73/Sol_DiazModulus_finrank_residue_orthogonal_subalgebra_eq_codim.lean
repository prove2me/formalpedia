-- Prove2me | solution 1 for DiazModulus.finrank_residue_orthogonal_subalgebra_eq_codim
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:36:53.284666+00:00
-- url     : https://prove2.me/submissions/e3d67f5b-c2fa-471f-8ee6-e743f7c80ada

import Mathlib
import Theorems.hex_f8.hex_05.Thm_DiazModulus_residue_pairing_degreeLT_nondegenerate
import Theorems.hex_a8.hex_71.Thm_DiazModulus_finrank_adjoinRoot_eq_natDegree

open Polynomial

namespace DiazModulus

theorem finrank_residue_orthogonal_subalgebra_eq_codim_aux_modLin {k : Type*} [Field k] (w : k[X]) :
    ∃ L : k[X] →ₗ[k] k[X], ∀ f, L f = f % w := by
  refine ⟨modByMonicHom (w * C w.leadingCoeff⁻¹), fun f => ?_⟩
  rw [mod_def]; rfl

theorem finrank_residue_orthogonal_subalgebra_eq_codim_aux_mod_mod {k : Type*} [Field k] (w : k[X]) (hw : w ≠ 0) (h : k[X]) :
    h % w % w = h % w :=
  (Polynomial.mod_eq_self_iff hw).2 (degree_mod_lt h hw)

theorem finrank_residue_orthogonal_subalgebra_eq_codim_aux_mul_mod {k : Type*} [Field k] (w : k[X]) (hw : w ≠ 0) (a h : k[X]) :
    (a * (h % w)) % w = (a * h) % w := by
  rw [mul_mod, finrank_residue_orthogonal_subalgebra_eq_codim_aux_mod_mod w hw, ← mul_mod]

theorem finrank_residue_orthogonal_subalgebra_eq_codim_aux_mk_mod {k : Type*} [Field k] (w : k[X]) (h : k[X]) :
    AdjoinRoot.mk w (h % w) = AdjoinRoot.mk w h := by
  rw [AdjoinRoot.mk_eq_mk]
  exact ⟨-(h / w), by have := EuclideanDomain.mod_add_div h w; linear_combination this⟩

theorem finrank_residue_orthogonal_subalgebra_eq_codim_aux_mod_mem {k : Type*} [Field k] (w : k[X]) (hw : w ≠ 0) (h : k[X]) :
    h % w ∈ degreeLT k w.natDegree := by
  rw [mem_degreeLT, ← degree_eq_natDegree hw]; exact degree_mod_lt h hw

theorem finrank_residue_orthogonal_subalgebra_eq_codim_aux_finrank_degreeLT {k : Type*} [Field k] (n : ℕ) :
    Module.finrank k (degreeLT k n) = n := by
  rw [(degreeLTEquiv k n).finrank_eq]; simp

/-- `mk w` restricted to `P_{ρ−1}` is a linear equivalence onto `k[X]/(w)`. -/
theorem finrank_residue_orthogonal_subalgebra_eq_codim_aux_equiv {k : Type*} [Field k] (w : k[X]) (hw : w ≠ 0) :
    ∃ e : degreeLT k w.natDegree ≃ₗ[k] AdjoinRoot w, ∀ f, e f = AdjoinRoot.mk w (f : k[X]) := by
  let e0 : degreeLT k w.natDegree →ₗ[k] AdjoinRoot w :=
    (AdjoinRoot.mkₐ w).toLinearMap.comp (degreeLT k w.natDegree).subtype
  have hinj : Function.Injective e0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have h0 : AdjoinRoot.mk w (f : k[X]) = 0 := hf
    rw [AdjoinRoot.mk_eq_zero] at h0
    have hd := f.2
    rw [mem_degreeLT, ← degree_eq_natDegree hw] at hd
    exact Subtype.ext (eq_zero_of_dvd_of_degree_lt h0 hd)
  have hfd : Module.finrank k (degreeLT k w.natDegree) = Module.finrank k (AdjoinRoot w) := by
    rw [finrank_residue_orthogonal_subalgebra_eq_codim_aux_finrank_degreeLT, finrank_adjoinRoot_eq_natDegree w hw]
  haveI : FiniteDimensional k (AdjoinRoot w) := (AdjoinRoot.powerBasis hw).finite
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfd).1 hinj
  exact ⟨LinearEquiv.ofBijective e0 ⟨hinj, hsurj⟩, fun f => rfl⟩

/-- `H⁰(ω) ≅ B^⊥`: the residue-orthogonal of a subalgebra `B` of codimension `p` has dimension `p`
and is a `B`-module. -/
theorem finrank_residue_orthogonal_subalgebra_eq_codim {k : Type*} [Field k] (w : k[X]) (hw : w ≠ 0) (ρ : ℕ) (hρ : w.natDegree = ρ) (h1 : 1 ≤ ρ)
    (B : Subalgebra k (AdjoinRoot w)) (p : ℕ)
    (hp : Module.finrank k (AdjoinRoot w) = Module.finrank k B + p)
    (G : Submodule k k[X]) (hG : ∀ g : k[X], g ∈ G ↔ g ∈ degreeLT k ρ ∧
      ∀ f : k[X], AdjoinRoot.mk w f ∈ B → ((f * g) % w).coeff (ρ - 1) = 0) :
    Module.finrank k G = p ∧ ∀ g ∈ G, ∀ f : k[X], AdjoinRoot.mk w f ∈ B → (f * g) % w ∈ G := by
  subst hρ
  refine ⟨?_, ?_⟩
  swap
  · intro g hg f hf
    rw [hG] at hg ⊢
    refine ⟨finrank_residue_orthogonal_subalgebra_eq_codim_aux_mod_mem w hw _, fun f' hf' => ?_⟩
    rw [finrank_residue_orthogonal_subalgebra_eq_codim_aux_mul_mod w hw, ← mul_assoc]
    apply hg.2
    rw [map_mul]; exact B.mul_mem hf' hf
  set V := degreeLT k w.natDegree with hVdef
  obtain ⟨L, hL⟩ := finrank_residue_orthogonal_subalgebra_eq_codim_aux_modLin w
  obtain ⟨e, he⟩ := finrank_residue_orthogonal_subalgebra_eq_codim_aux_equiv w hw
  haveI : FiniteDimensional k (AdjoinRoot w) := (AdjoinRoot.powerBasis hw).finite
  haveI : FiniteDimensional k V := LinearEquiv.finiteDimensional e.symm
  -- the pairing
  let T : k[X] →ₗ[k] k[X] →ₗ[k] k :=
    (LinearMap.mul k k[X]).compr₂ ((lcoeff k (w.natDegree - 1)).comp L)
  have hT : ∀ f g, T f g = ((f * g) % w).coeff (w.natDegree - 1) := by
    intro f g; simp [T, hL]
  -- B pulled back to V
  let Bp : Submodule k V := (Subalgebra.toSubmodule B).comap (e : V →ₗ[k] AdjoinRoot w)
  have hBp : Module.finrank k Bp = Module.finrank k B := by
    have : Bp = (Subalgebra.toSubmodule B).map (e.symm : AdjoinRoot w →ₗ[k] V) :=
      Submodule.comap_equiv_eq_map_symm e _
    rw [this, LinearEquiv.finrank_map_eq]; rfl
  let ΨV : V →ₗ[k] Module.Dual k V := V.subtype.dualMap.comp (T.flip.comp V.subtype)
  have hΨV : ∀ g f : V, ΨV g f = T f g := fun g f => rfl
  have hΨinj : Function.Injective ΨV := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    apply Subtype.ext
    refine residue_pairing_degreeLT_nondegenerate w hw _ rfl h1 g g.2 (fun f hf => ?_)
    have := LinearMap.congr_fun hg ⟨f, hf⟩
    rw [hΨV, hT] at this; exact this
  have hΨsurj : Function.Surjective ΨV :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 hΨinj
  let Φ : V →ₗ[k] Module.Dual k Bp := Bp.subtype.dualMap.comp ΨV
  have hΦsurj : Function.Surjective Φ := by
    have hi : Function.Injective (Bp.subtype : Bp →ₗ[k] V) := Bp.injective_subtype
    have h := (LinearMap.dualMap_surjective_of_injective (K := k) (V₁ := Bp) (V₂ := V) hi).comp hΨsurj
    exact h
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  have hdB : Module.finrank k (Module.Dual k Bp) = Module.finrank k Bp := Subspace.dual_finrank_eq (K := k) (V := Bp)
  rw [LinearMap.range_eq_top.2 hΦsurj, finrank_top, hdB, hBp,
    finrank_residue_orthogonal_subalgebra_eq_codim_aux_finrank_degreeLT] at hrk
  rw [finrank_adjoinRoot_eq_natDegree w hw] at hp
  have hGle : G ≤ V := fun g hg => ((hG g).1 hg).1
  have hker : G.comap V.subtype = LinearMap.ker Φ := by
    ext g
    simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_ker]
    rw [hG]
    constructor
    · rintro ⟨-, hg⟩
      ext b
      change T ((b : V) : k[X]) g = 0
      rw [hT]
      apply hg
      have := b.2
      simp only [Bp, Submodule.mem_comap, Subalgebra.mem_toSubmodule] at this
      rw [← he]; exact this
    · intro hg
      refine ⟨g.2, fun f hf => ?_⟩
      have hfV : f % w ∈ V := finrank_residue_orthogonal_subalgebra_eq_codim_aux_mod_mem w hw f
      have hb : (⟨f % w, hfV⟩ : V) ∈ Bp := by
        simp only [Bp, Submodule.mem_comap, LinearEquiv.coe_coe, he,
          finrank_residue_orthogonal_subalgebra_eq_codim_aux_mk_mod, Subalgebra.mem_toSubmodule]
        exact hf
      have := LinearMap.congr_fun hg ⟨_, hb⟩
      change T (f % w) g = 0 at this
      rw [hT, mul_comm, finrank_residue_orthogonal_subalgebra_eq_codim_aux_mul_mod w hw, mul_comm] at this
      exact this
  have := (Submodule.comapSubtypeEquivOfLe hGle).finrank_eq
  rw [← this, hker]
  omega

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] (w : k[X]) (hw : w ≠ 0) (ρ : ℕ) (hρ : w.natDegree = ρ) (h1 : 1 ≤ ρ)
    (B : Subalgebra k (AdjoinRoot w)) (p : ℕ)
    (hp : Module.finrank k (AdjoinRoot w) = Module.finrank k B + p)
    (G : Submodule k k[X]) (hG : ∀ g : k[X], g ∈ G ↔ g ∈ degreeLT k ρ ∧
      ∀ f : k[X], AdjoinRoot.mk w f ∈ B → ((f * g) % w).coeff (ρ - 1) = 0) :
    Module.finrank k G = p ∧ ∀ g ∈ G, ∀ f : k[X], AdjoinRoot.mk w f ∈ B → (f * g) % w ∈ G :=
  DiazModulus.finrank_residue_orthogonal_subalgebra_eq_codim w hw ρ hρ h1 B p hp G hG
