-- Prove2me | solution 1 for SYK.MatrixAnalysis.eigenvalues_eq_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:31:47.468982+00:00
-- url     : https://prove2.me/submissions/45efd848-26f2-4709-80d2-6c834c4225a8

module
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d3.hex_2c.Def_SYK_Analysis_Matrix_SingularValues
section
public section
set_option autoImplicit false
noncomputable section
namespace SYK.MatrixAnalysis
section InfrastructureA
open scoped InnerProductSpace
section
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
omit [FiniteDimensional 𝕜 E] in
/-- Rayleigh quotient expansion in an orthonormal eigenbasis. -/
private theorem re_inner_eq_sum {ι : Type*} [Fintype ι] (T : E →ₗ[𝕜] E) (hT : T.IsSymmetric)
    (e : OrthonormalBasis ι 𝕜 E) (ν : ι → ℝ) (he : ∀ j, T (e j) = (ν j : 𝕜) • e j) (x : E) :
    RCLike.re ⟪x, T x⟫_𝕜 = ∑ j, ν j * ‖⟪e j, x⟫_𝕜‖ ^ 2 := by
  have h1 : ⟪x, T x⟫_𝕜 = ∑ j, ⟪x, e j⟫_𝕜 * ⟪e j, T x⟫_𝕜 := (e.sum_inner_mul_inner x (T x)).symm
  have h2 : ∀ j, ⟪e j, T x⟫_𝕜 = (ν j : 𝕜) * ⟪e j, x⟫_𝕜 := by
    intro j
    rw [← hT, he, inner_smul_left, RCLike.conj_ofReal]
  rw [h1, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h2, ← inner_conj_symm x (e j), mul_left_comm, RCLike.conj_mul]
  rw [← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
omit [FiniteDimensional 𝕜 E] in
private theorem re_inner_le_of_orth_head (T : E →ₗ[𝕜] E) (hT : T.IsSymmetric) {n : ℕ}
    (e : OrthonormalBasis (Fin n) 𝕜 E) (ν : Fin n → ℝ) (hν : Antitone ν)
    (he : ∀ j, T (e j) = (ν j : 𝕜) • e j) (i : Fin n) (x : E)
    (hx : ∀ j, j < i → ⟪e j, x⟫_𝕜 = 0) :
    RCLike.re ⟪x, T x⟫_𝕜 ≤ ν i * ‖x‖ ^ 2 := by
  rw [re_inner_eq_sum T hT e ν he x, ← e.sum_sq_norm_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases lt_or_ge j i with h | h
  · simp [hx j h]
  · exact mul_le_mul_of_nonneg_right (hν h) (by positivity)
omit [FiniteDimensional 𝕜 E] in
private theorem le_re_inner_of_orth_tail (T : E →ₗ[𝕜] E) (hT : T.IsSymmetric) {n : ℕ}
    (e : OrthonormalBasis (Fin n) 𝕜 E) (ν : Fin n → ℝ) (hν : Antitone ν)
    (he : ∀ j, T (e j) = (ν j : 𝕜) • e j) (i : Fin n) (x : E)
    (hx : ∀ j, i < j → ⟪e j, x⟫_𝕜 = 0) :
    ν i * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_𝕜 := by
  rw [re_inner_eq_sum T hT e ν he x, ← e.sum_sq_norm_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases lt_or_ge i j with h | h
  · simp [hx j h]
  · exact mul_le_mul_of_nonneg_right (hν h) (by positivity)
private theorem exists_ne_zero_orth {ι : Type*} [Fintype ι] (v : ι → E)
    (h : Fintype.card ι < Module.finrank 𝕜 E) :
    ∃ x : E, x ≠ 0 ∧ ∀ k, ⟪v k, x⟫_𝕜 = 0 := by
  let f : E →ₗ[𝕜] (ι → 𝕜) := LinearMap.pi fun k => innerₛₗ 𝕜 (v k)
  have hker : LinearMap.ker f ≠ ⊥ :=
    f.ker_ne_bot_of_finrank_lt (by rwa [Module.finrank_fintype_fun_eq_card])
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨x, hx0, fun k => ?_⟩
  have := congrFun (LinearMap.mem_ker.mp hx) k
  simpa [f] using this
private theorem eigenvalues_le_of_forall (T : E →ₗ[𝕜] E) (hT : T.IsSymmetric) {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) (i : Fin n) {ι : Type*} [Fintype ι] (u : ι → E)
    (hu : Fintype.card ι ≤ i) (c : ℝ)
    (h : ∀ x, (∀ k, ⟪u k, x⟫_𝕜 = 0) → RCLike.re ⟪x, T x⟫_𝕜 ≤ c * ‖x‖ ^ 2) :
    hT.eigenvalues hn i ≤ c := by
  let b := hT.eigenvectorBasis hn
  let w : ι ⊕ Fin (n - 1 - i) → E :=
    Sum.elim u fun j => b ⟨i + 1 + j, by omega⟩
  have hcard : Fintype.card (ι ⊕ Fin (n - 1 - i)) < Module.finrank 𝕜 E := by
    rw [Fintype.card_sum, Fintype.card_fin, hn]
    have := i.2
    omega
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_orth w hcard
  have h1 := h x (fun k => hx (Sum.inl k))
  have h2 := le_re_inner_of_orth_tail T hT b _ (hT.eigenvalues_antitone hn)
    (hT.apply_eigenvectorBasis hn) i x (fun j hj => by
      have := hx (Sum.inr ⟨j - i - 1, by omega⟩)
      simp only [w, Sum.elim_inr] at this
      convert this using 3
      ext
      simp only
      omega)
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  exact le_of_mul_le_mul_right (h2.trans h1) hpos
private theorem le_eigenvalues_of_forall (T : E →ₗ[𝕜] E) (hT : T.IsSymmetric) {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) (i : Fin n) {ι : Type*} [Fintype ι] (u : ι → E)
    (hu : Fintype.card ι + i + 1 ≤ n) (c : ℝ)
    (h : ∀ x, (∀ k, ⟪u k, x⟫_𝕜 = 0) → c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_𝕜) :
    c ≤ hT.eigenvalues hn i := by
  let b := hT.eigenvectorBasis hn
  let w : ι ⊕ Fin i → E :=
    Sum.elim u fun j => b ⟨j, by omega⟩
  have hcard : Fintype.card (ι ⊕ Fin i) < Module.finrank 𝕜 E := by
    rw [Fintype.card_sum, Fintype.card_fin, hn]
    omega
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_orth w hcard
  have h1 := h x (fun k => hx (Sum.inl k))
  have h2 := re_inner_le_of_orth_head T hT b _ (hT.eigenvalues_antitone hn)
    (hT.apply_eigenvectorBasis hn) i x (fun j hj => by
      have := hx (Sum.inr ⟨j, hj⟩)
      simpa only [w, Sum.elim_inr] using this)
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  exact le_of_mul_le_mul_right (h1.trans h2) hpos
end
end InfrastructureA
section InfrastructureB
open scoped InnerProductSpace
section
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
end
end InfrastructureB
section InfrastructureC
open Finset
section
end
end InfrastructureC
section InfrastructureD
open scoped InnerProductSpace
open Finset
section
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
set_option quotPrecheck false in
local notation "bas" T => (LinearMap.isSymmetric_adjoint_comp_self T).eigenvectorBasis rfl
end
end InfrastructureD
section InfrastructureE
open scoped InnerProductSpace
open Finset
section
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
set_option quotPrecheck false in
local notation "bas" T => (LinearMap.isSymmetric_adjoint_comp_self T).eigenvectorBasis rfl
end
end InfrastructureE
section InfrastructureF
open scoped InnerProductSpace
open Finset
section
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
end
section MatrixEigenbasis
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
end MatrixEigenbasis
end InfrastructureF
end SYK.MatrixAnalysis
end
end
end

set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open SYK SYK.MatrixAnalysis
open scoped InnerProductSpace
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
namespace SYK.MatrixAnalysis
theorem _root_.solution (T : E →ₗ[𝕜] E) (hT : T.IsSymmetric) {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) (e : OrthonormalBasis (Fin n) 𝕜 E) (ν : Fin n → ℝ)
    (hν : Antitone ν) (he : ∀ j, T (e j) = (ν j : 𝕜) • e j) :
    hT.eigenvalues hn = ν := by
  funext i
  apply le_antisymm
  · refine eigenvalues_le_of_forall T hT hn i (fun j : Fin i => e ⟨j, by omega⟩)
      (by simp) _ fun x hx => ?_
    exact re_inner_le_of_orth_head T hT e ν hν he i x (fun j hj => hx ⟨j, hj⟩)
  · refine le_eigenvalues_of_forall T hT hn i
      (fun j : Fin (n - 1 - i) => e ⟨i + 1 + j, by omega⟩) (by simp; omega) _ fun x hx => ?_
    refine le_re_inner_of_orth_tail T hT e ν hν he i x (fun j hj => ?_)
    have := hx ⟨j - i - 1, by omega⟩
    convert this using 3
    ext
    simp only
    omega
end SYK.MatrixAnalysis
