-- Prove2me | solution 1 for TucciCIT.eq_2_5_svd
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:05:55.403041+00:00
-- url     : https://prove2.me/submissions/ee2a0441-a5ea-43e8-84b7-4b46e9739942

import Mathlib
open scoped Matrix ComplexOrder
open Matrix

namespace P2MSvd

lemma svd_core {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (hXY : Fintype.card X ≤ Fintype.card Y) (Φ : Matrix X Y ℂ) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hΦ : Φ * Φᴴ = diagonal fun x => ((p x : ℝ) : ℂ)) :
    ∃ (e : X ↪ Y) (V : Matrix.unitaryGroup Y ℂ), ∀ x y,
      (Φ * (V : Matrix Y Y ℂ)ᴴ) x y = if y = e x then ((Real.sqrt (p x) : ℝ) : ℂ) else 0 := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hXY
  let r : X → EuclideanSpace ℂ Y := fun x => WithLp.toLp 2 (fun z => Φ x z)
  have hr : ∀ x x', inner ℂ (r x) (r x') = if x' = x then ((p x : ℝ) : ℂ) else 0 := by
    intro x x'
    have := congrFun (congrFun hΦ x') x
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply] at this
    simp only [r, PiLp.inner_apply, RCLike.inner_apply]
    simp only [Complex.star_def] at this
    rw [this]
    split_ifs with h
    · subst h; rfl
    · rfl
  have hrn : ∀ x, p x = 0 → r x = 0 := by
    intro x hx
    have h := hr x x
    simp only [if_true, hx, Complex.ofReal_zero, inner_self_eq_zero] at h
    exact h
  let f : X → EuclideanSpace ℂ Y := fun x =>
    if p x = 0 then 0 else (((Real.sqrt (p x))⁻¹ : ℝ) : ℂ) • r x
  have hf : ∀ x x', p x ≠ 0 → p x' ≠ 0 → inner ℂ (f x) (f x') = if x = x' then (1 : ℂ) else 0 := by
    intro x x' hx hx'
    simp only [f, hx, hx', if_false, inner_smul_left, inner_smul_right, hr]
    by_cases h : x = x'
    · subst h
      simp only [if_true]
      have : (0 : ℝ) < p x := lt_of_le_of_ne (hp x) (Ne.symm hx)
      have hs : Real.sqrt (p x) ≠ 0 := (Real.sqrt_pos.2 this).ne'
      rw [Complex.conj_ofReal]
      have h1 : ((Real.sqrt (p x))⁻¹ : ℝ) * (((Real.sqrt (p x))⁻¹ : ℝ) * p x) = 1 := by
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hp x)]; field_simp
      exact_mod_cast h1
    · simp [h, Ne.symm h]
  let v : Y → EuclideanSpace ℂ Y := Function.extend e f 0
  have hv : ∀ x, v (e x) = f x := fun x => e.injective.extend_apply f 0 x
  let S : Set Y := {y | ∃ x, e x = y ∧ p x ≠ 0}
  have hon : Orthonormal ℂ (S.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, x, rfl, hx⟩ ⟨j, x', rfl, hx'⟩
    simp only [Set.domRestrict_apply, hv]
    rw [hf x x' hx hx']
    simp [e.injective.eq_iff]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp) hon
  let Vm : Matrix Y Y ℂ := Matrix.of fun y z => b y z
  have hVm : Vm ∈ Matrix.unitaryGroup Y ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y y'
    have := (orthonormal_iff_ite.1 b.orthonormal) y' y
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply, Vm]
    simp only [PiLp.inner_apply, RCLike.inner_apply] at this
    rw [show (∑ j, b y j * star (b y' j)) = ∑ j, b y j * (starRingEnd ℂ) (b y' j) from rfl, this]
    by_cases h : y' = y
    · simp [h]
    · simp [h, Ne.symm h]
  refine ⟨e, ⟨Vm, hVm⟩, ?_⟩
  intro x y
  have hent : (Φ * Vmᴴ) x y = inner ℂ (b y) (r x) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Vm, Matrix.of_apply, r, PiLp.inner_apply,
      RCLike.inner_apply]
    rfl
  show (Φ * Vmᴴ) x y = _
  rw [hent]
  by_cases hx : p x = 0
  · rw [hrn x hx]; simp [hx]
  · have hbx : b (e x) = f x := by
      rw [hb (e x) ⟨x, rfl, hx⟩, hv]
    have hrx : r x = ((Real.sqrt (p x) : ℝ) : ℂ) • f x := by
      simp only [f, hx, if_false, smul_smul]
      have : (0 : ℝ) < p x := lt_of_le_of_ne (hp x) (Ne.symm hx)
      have hs : Real.sqrt (p x) ≠ 0 := (Real.sqrt_pos.2 this).ne'
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hs]; simp
    rw [hrx, inner_smul_right]
    by_cases hy : y = e x
    · subst hy
      rw [hbx, hf x x hx hx]; simp
    · have h0 : inner ℂ (b y) (b (e x)) = (0 : ℂ) := by
        have := (orthonormal_iff_ite.1 b.orthonormal) y (e x)
        simpa [hy] using this
      rw [← hbx, h0]; simp [hy]


end P2MSvd

open scoped Matrix ComplexOrder

theorem solution {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (hXY : Fintype.card X ≤ Fintype.card Y) (ψ : Matrix X Y ℂ) :
    ∃ (e : X ↪ Y) (U : Matrix.unitaryGroup X ℂ) (V : Matrix.unitaryGroup Y ℂ) (p : X → ℝ),
      (∀ x, 0 ≤ p x) ∧
      (∀ x y, ((U : Matrix X X ℂ) * ψ * (V : Matrix Y Y ℂ)ᴴ) x y =
        if y = e x then ((Real.sqrt (p x) : ℝ) : ℂ) else 0) ∧
      (U : Matrix X X ℂ) * (ψ * ψᴴ) * (U : Matrix X X ℂ)ᴴ =
        Matrix.diagonal (fun x => ((p x : ℝ) : ℂ)) ∧
      ((∑ x, ∑ y, ‖ψ x y‖ ^ 2 = 1) → ∑ x, p x = 1) := by
  classical
  have hH : (ψ * ψᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self ψ
  have hpsd : (ψ * ψᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose ψ
  set Wu := hH.eigenvectorUnitary with hWu
  set p : X → ℝ := hH.eigenvalues with hpdef
  have hp : ∀ x, 0 ≤ p x := hpsd.eigenvalues_nonneg
  have hW1 : (Wu : Matrix X X ℂ)ᴴ * (Wu : Matrix X X ℂ) = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 Wu.2
    simpa [Matrix.star_eq_conjTranspose] using this
  have hW2 : (Wu : Matrix X X ℂ) * (Wu : Matrix X X ℂ)ᴴ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff).1 Wu.2
    simpa [Matrix.star_eq_conjTranspose] using this
  have hspec : ψ * ψᴴ = (Wu : Matrix X X ℂ) * Matrix.diagonal (fun i => ((p i : ℝ) : ℂ)) *
      (Wu : Matrix X X ℂ)ᴴ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hUd : (Wu : Matrix X X ℂ)ᴴ * (ψ * ψᴴ) * (Wu : Matrix X X ℂ)ᴴᴴ =
      Matrix.diagonal (fun x => ((p x : ℝ) : ℂ)) := by
    rw [hspec, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Wu : Matrix X X ℂ)ᴴ, hW1, Matrix.one_mul, Matrix.mul_one]
  have hΦ : ((Wu : Matrix X X ℂ)ᴴ * ψ) * ((Wu : Matrix X X ℂ)ᴴ * ψ)ᴴ =
      Matrix.diagonal (fun x => ((p x : ℝ) : ℂ)) := by
    rw [← hUd]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  obtain ⟨e, V, hV⟩ := P2MSvd.svd_core hXY _ p hp hΦ
  have hUmem : (Wu : Matrix X X ℂ)ᴴ ∈ Matrix.unitaryGroup X ℂ := by
    have := (star Wu).2
    simpa [Matrix.star_eq_conjTranspose] using this
  refine ⟨e, ⟨_, hUmem⟩, V, p, hp, hV, hUd, ?_⟩
  intro h1
  have htr := congrArg Matrix.trace hUd
  rw [Matrix.trace_mul_cycle, Matrix.conjTranspose_conjTranspose, hW2, Matrix.one_mul,
    Matrix.trace_diagonal] at htr
  have h2 : (ψ * ψᴴ).trace = ((∑ x, ∑ y, ‖ψ x y‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.star_def, Complex.mul_conj']; push_cast; ring
  rw [h2, h1] at htr
  have : ((∑ x, p x : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]; simpa using htr.symm
  exact_mod_cast this
