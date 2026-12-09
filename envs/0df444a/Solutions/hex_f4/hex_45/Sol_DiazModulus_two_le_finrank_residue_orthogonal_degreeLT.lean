-- Prove2me | solution 1 for DiazModulus.two_le_finrank_residue_orthogonal_degreeLT
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:35:21.190817+00:00
-- url     : https://prove2.me/submissions/c14384a3-5730-4fd4-bf5c-4a298dc535e8

import Mathlib
import Theorems.hex_e5.hex_73.Thm_DiazModulus_finrank_residue_orthogonal_subalgebra_eq_codim
import Theorems.hex_a8.hex_71.Thm_DiazModulus_finrank_adjoinRoot_eq_natDegree

open Polynomial

namespace DiazModulus

theorem two_le_finrank_residue_orthogonal_degreeLT_aux_modLin {k : Type*} [Field k] (w : k[X]) :
    ∃ L : k[X] →ₗ[k] k[X], ∀ f, L f = f % w := by
  refine ⟨modByMonicHom (w * C w.leadingCoeff⁻¹), fun f => ?_⟩
  rw [mod_def]; rfl

theorem two_le_finrank_residue_orthogonal_degreeLT_aux_finrank_degreeLT {k : Type*} [Field k] (n : ℕ) :
    Module.finrank k (degreeLT k n) = n := by
  rw [(degreeLTEquiv k n).finrank_eq]; simp

instance two_le_finrank_residue_orthogonal_degreeLT_aux_fd {k : Type*} [Field k] (n : ℕ) : FiniteDimensional k (degreeLT k n) :=
  LinearEquiv.finiteDimensional (degreeLTEquiv k n).symm

/-- The residue-orthogonal `B^⊥` as a submodule of `k[X]`. -/
theorem two_le_finrank_residue_orthogonal_degreeLT_aux_G {k : Type*} [Field k] (w : k[X]) (ρ : ℕ) (B : Subalgebra k (AdjoinRoot w)) :
    ∃ G : Submodule k k[X], ∀ g : k[X], g ∈ G ↔ g ∈ degreeLT k ρ ∧
      ∀ f : k[X], AdjoinRoot.mk w f ∈ B → ((f * g) % w).coeff (ρ - 1) = 0 := by
  obtain ⟨L, hL⟩ := two_le_finrank_residue_orthogonal_degreeLT_aux_modLin w
  let T : k[X] →ₗ[k] k[X] →ₗ[k] k := (LinearMap.mul k k[X]).compr₂ ((lcoeff k (ρ - 1)).comp L)
  have hT : ∀ f g, T f g = ((f * g) % w).coeff (ρ - 1) := by intro f g; simp [T, hL]
  refine ⟨degreeLT k ρ ⊓ ⨅ (f : k[X]) (_ : AdjoinRoot.mk w f ∈ B), LinearMap.ker (T f), ?_⟩
  intro g
  simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, hT]

/-- Elementary Lemma G, Lemma Q: for `p ≥ 2` the space `Q = {q ∈ P_{ρ−p} : q mod w ∈ B^⊥}` (orthogonal
for `τ = coeff_{ρ−1}`) has dimension `≥ 2`. -/
theorem two_le_finrank_residue_orthogonal_degreeLT {k : Type*} [Field k] (ρ p : ℕ) (w : k[X]) (hw : w ≠ 0) (hρ : w.natDegree = ρ)
    (B : Subalgebra k (AdjoinRoot w))
    (hp : Module.finrank k (AdjoinRoot w) = Module.finrank k B + p) (hp2 : 2 ≤ p)
    (Q : Submodule k k[X]) (hQ : ∀ q : k[X], q ∈ Q ↔ q ∈ degreeLT k (ρ - p + 1) ∧
      ∀ f : k[X], AdjoinRoot.mk w f ∈ B → ((f * q) % w).coeff (ρ - 1) = 0) :
    2 ≤ Module.finrank k Q := by
  have hA := finrank_adjoinRoot_eq_natDegree w hw
  have hρp : p ≤ ρ := by omega
  obtain ⟨G, hG⟩ := two_le_finrank_residue_orthogonal_degreeLT_aux_G w ρ B
  have hGd := (finrank_residue_orthogonal_subalgebra_eq_codim w hw ρ hρ (by omega) B p hp G hG).1
  -- G ⊆ P_{ρ−2}
  have hG1 : G ≤ degreeLT k (ρ - 1) := by
    intro g hg
    obtain ⟨hgV, hgB⟩ := (hG g).1 hg
    have h1 := hgB 1 (by rw [map_one]; exact B.one_mem)
    have hlt : g.degree < w.degree := by
      rw [degree_eq_natDegree hw, hρ]; exact mem_degreeLT.1 hgV
    rw [one_mul, (Polynomial.mod_eq_self_iff hw).2 hlt] at h1
    rw [mem_degreeLT] at hgV ⊢
    by_cases hg0 : g = 0
    · simp [hg0]
    rw [degree_eq_natDegree hg0] at hgV ⊢
    have hgd : g.natDegree < ρ := by exact_mod_cast hgV
    have : g.natDegree ≠ ρ - 1 := by
      intro e; rw [← e, coeff_natDegree, leadingCoeff_eq_zero] at h1; exact hg0 h1
    exact_mod_cast (by omega)
  have hQeq : Q = G ⊓ degreeLT k (ρ - p + 1) := by
    ext q
    rw [Submodule.mem_inf, hQ, hG]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨?_, h2⟩, h1⟩
      exact degreeLT_mono (by omega) h1
    · rintro ⟨⟨-, h2⟩, h1⟩; exact ⟨h1, h2⟩
  haveI : FiniteDimensional k G := Submodule.finiteDimensional_of_le hG1
  have hsup : G ⊔ degreeLT k (ρ - p + 1) ≤ degreeLT k (ρ - 1) :=
    sup_le hG1 (degreeLT_mono (by omega))
  have h1 := Submodule.finrank_mono hsup
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq G (degreeLT k (ρ - p + 1))
  rw [two_le_finrank_residue_orthogonal_degreeLT_aux_finrank_degreeLT] at h1 h2
  rw [hQeq]
  omega

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] (ρ p : ℕ) (w : k[X]) (hw : w ≠ 0) (hρ : w.natDegree = ρ)
    (B : Subalgebra k (AdjoinRoot w))
    (hp : Module.finrank k (AdjoinRoot w) = Module.finrank k B + p) (hp2 : 2 ≤ p)
    (Q : Submodule k k[X]) (hQ : ∀ q : k[X], q ∈ Q ↔ q ∈ degreeLT k (ρ - p + 1) ∧
      ∀ f : k[X], AdjoinRoot.mk w f ∈ B → ((f * q) % w).coeff (ρ - 1) = 0) :
    2 ≤ Module.finrank k Q :=
  DiazModulus.two_le_finrank_residue_orthogonal_degreeLT ρ p w hw hρ B hp hp2 Q hQ
