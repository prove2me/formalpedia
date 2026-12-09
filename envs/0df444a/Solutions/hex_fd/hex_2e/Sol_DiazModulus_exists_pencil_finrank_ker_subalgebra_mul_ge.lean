-- Prove2me | solution 1 for DiazModulus.exists_pencil_finrank_ker_subalgebra_mul_ge
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:33:49.01441+00:00
-- url     : https://prove2.me/submissions/23dab2c3-f0b3-417c-ba8b-b8b6c3e62f32

import Mathlib
import Theorems.hex_f4.hex_45.Thm_DiazModulus_two_le_finrank_residue_orthogonal_degreeLT
import Theorems.hex_25.hex_d8.Thm_DiazModulus_finrank_pencil_ker_subalgebra_mul_add_ge
import Theorems.hex_a8.hex_71.Thm_DiazModulus_finrank_adjoinRoot_eq_natDegree

open Polynomial

namespace DiazModulus

theorem exists_pencil_finrank_ker_subalgebra_mul_ge_aux_modLin {k : Type*} [Field k] (w : k[X]) :
    ∃ L : k[X] →ₗ[k] k[X], ∀ f, L f = f % w := by
  refine ⟨modByMonicHom (w * C w.leadingCoeff⁻¹), fun f => ?_⟩
  rw [mod_def]; rfl

theorem exists_pencil_finrank_ker_subalgebra_mul_ge_aux_Q {k : Type*} [Field k] (w : k[X]) (ρ d : ℕ) (B : Subalgebra k (AdjoinRoot w)) :
    ∃ G : Submodule k k[X], ∀ g : k[X], g ∈ G ↔ g ∈ degreeLT k d ∧
      ∀ f : k[X], AdjoinRoot.mk w f ∈ B → ((f * g) % w).coeff (ρ - 1) = 0 := by
  obtain ⟨L, hL⟩ := exists_pencil_finrank_ker_subalgebra_mul_ge_aux_modLin w
  let T : k[X] →ₗ[k] k[X] →ₗ[k] k := (LinearMap.mul k k[X]).compr₂ ((lcoeff k (ρ - 1)).comp L)
  have hT : ∀ f g, T f g = ((f * g) % w).coeff (ρ - 1) := by intro f g; simp [T, hL]
  refine ⟨degreeLT k d ⊓ ⨅ (f : k[X]) (_ : AdjoinRoot.mk w f ∈ B), LinearMap.ker (T f), ?_⟩
  intro g
  simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, hT]

theorem exists_pencil_finrank_ker_subalgebra_mul_ge_aux_natDegree {k : Type*} [Field k] (q : k[X]) (d : ℕ)
    (h : q ∈ degreeLT k (d + 1)) : q.natDegree ≤ d := by
  rw [mem_degreeLT] at h
  by_cases hq : q = 0
  · simp [hq]
  rw [degree_eq_natDegree hq] at h
  have : q.natDegree < d + 1 := by exact_mod_cast h
  omega

/-- **Lemma G, curve-free** (corollary of `two_le_finrank_residue_orthogonal_degreeLT` + `finrank_pencil_ker_subalgebra_mul_add_ge` with `r = ρ − p`). For a subalgebra `B ⊆ k[X]/(w)` of codimension `p ≥ 2` there
is a pencil `(a, b)` with `dim {z : az, bz ∈ N(w, B, f₀)} ≥ dim N − p = m + 1 − 2p`
(equivalently `a(h) ≤ p` for `h = a/b`). -/
theorem exists_pencil_finrank_ker_subalgebra_mul_ge {k : Type*} [Field k] (m p : ℕ) (w f₀ : k[X]) (hw : w ≠ 0)
    (hρ : w.natDegree ≤ m + 1) (hf₀ : IsCoprime f₀ w) (B : Subalgebra k (AdjoinRoot w))
    (hp : Module.finrank k (AdjoinRoot w) = Module.finrank k B + p) (hp2 : 2 ≤ p)
    (N : Submodule k k[X]) (hN : ∀ f : k[X], f ∈ N ↔ f ∈ degreeLT k (m + 1) ∧
      ∃ b ∈ B, AdjoinRoot.mk w f = b * AdjoinRoot.mk w f₀) :
    ∃ a b : k[X], LinearIndependent k ![a, b] ∧
      m + 1 ≤ Module.finrank k ↥(N.comap (LinearMap.mulLeft k a) ⊓ N.comap (LinearMap.mulLeft k b)) + 2 * p := by
  classical
  set ρ := w.natDegree with hρdef
  have hA := finrank_adjoinRoot_eq_natDegree w hw
  have hρp : p ≤ ρ := by omega
  obtain ⟨Q, hQ⟩ := exists_pencil_finrank_ker_subalgebra_mul_ge_aux_Q w ρ (ρ - p + 1) B
  have hQ2 := two_le_finrank_residue_orthogonal_degreeLT ρ p w hw rfl B hp hp2 Q hQ
  -- two independent elements of Q
  have hQne : ∃ q : Q, q ≠ 0 := by
    by_contra h
    push_neg at h
    have : Subsingleton Q := ⟨fun x y => by rw [h x, h y]⟩
    rw [Module.finrank_zero_of_subsingleton] at hQ2
    omega
  obtain ⟨x, hx⟩ := hQne
  obtain ⟨y, hxy⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := k) (M := Q)
    (by omega) hx
  set q₁ : k[X] := (x : k[X])
  set q₂ : k[X] := (y : k[X])
  have hli : LinearIndependent k ![q₁, q₂] := by
    rw [LinearIndependent.pair_iff] at hxy ⊢
    intro s t hst
    apply hxy s t
    apply Subtype.ext
    simpa using hst
  have hx' := (hQ q₁).1 x.2
  have hy' := (hQ q₂).1 y.2
  obtain ⟨q₁', q₂', h1, h2, hu⟩ := extract_gcd q₁ q₂
  set δ := gcd q₁ q₂
  have hcop : IsCoprime q₁' q₂' := (gcd_isUnit_iff q₁' q₂').1 hu
  have hU := finrank_pencil_ker_subalgebra_mul_add_ge m ρ p (ρ - p) w f₀ hw rfl (by omega) hf₀ B hp N hN q₁ q₂ hli
    (exists_pencil_finrank_ker_subalgebra_mul_ge_aux_natDegree _ _ hx'.1) (exists_pencil_finrank_ker_subalgebra_mul_ge_aux_natDegree _ _ hy'.1)
    hx'.2 hy'.2 δ q₁' q₂' h1 h2 hcop
  refine ⟨q₁', q₂', ?_, by omega⟩
  rw [LinearIndependent.pair_iff] at hli ⊢
  intro s t hst
  apply hli s t
  rw [h1, h2]
  have : δ * (s • q₁' + t • q₂') = 0 := by rw [hst, mul_zero]
  rw [mul_add, mul_smul_comm, mul_smul_comm] at this
  exact this

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] (m p : ℕ) (w f₀ : k[X]) (hw : w ≠ 0)
    (hρ : w.natDegree ≤ m + 1) (hf₀ : IsCoprime f₀ w) (B : Subalgebra k (AdjoinRoot w))
    (hp : Module.finrank k (AdjoinRoot w) = Module.finrank k B + p) (hp2 : 2 ≤ p)
    (N : Submodule k k[X]) (hN : ∀ f : k[X], f ∈ N ↔ f ∈ degreeLT k (m + 1) ∧
      ∃ b ∈ B, AdjoinRoot.mk w f = b * AdjoinRoot.mk w f₀) :
    ∃ a b : k[X], LinearIndependent k ![a, b] ∧
      m + 1 ≤ Module.finrank k ↥(N.comap (LinearMap.mulLeft k a) ⊓ N.comap (LinearMap.mulLeft k b)) + 2 * p :=
  DiazModulus.exists_pencil_finrank_ker_subalgebra_mul_ge m p w f₀ hw hρ hf₀ B hp hp2 N hN
