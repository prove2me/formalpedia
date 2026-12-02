-- Prove2me | solution 1 for SignSymRat.Hierarchy.approximation_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:22:40.54021+00:00
-- url     : https://prove2.me/submissions/8a519f98-b47c-442f-a806-f04b25aee9fb

import Definitions.hex_53.hex_1a.Def_SignSymRat_Hierarchy_Setting
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.EReal.Basic
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MvPolynomial
private noncomputable def polyMap {n : ℕ} (K : Set (Fin n → ℝ)) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(K, ℝ) where
  toFun p := ⟨fun x => eval x.1 p, (MvPolynomial.continuous_eval p).comp continuous_subtype_val⟩
  map_one' := by ext x; simp
  map_mul' := by intro p q; ext x; simp
  map_zero' := by ext x; simp
  map_add' := by intro p q; ext x; simp
  commutes' := by intro r; ext x; simp

private theorem polyMap_sep {n : ℕ} (K : Set (Fin n → ℝ)) :
    (polyMap K).range.SeparatesPoints := by
  intro x y hxy
  have hi : ∃ i, x.1 i ≠ y.1 i := by
    by_contra! h
    exact hxy (Subtype.ext (funext h))
  obtain ⟨i, hi⟩ := hi
  refine ⟨fun z : K => z.1 i, ⟨polyMap K (X i), ⟨X i, rfl⟩, ?_⟩, hi⟩
  ext z
  simp [polyMap]

private theorem polynomial_approx_below {n : ℕ} (K : Set (Fin n → ℝ))
    (hK : IsCompact K) (f : K → ℝ) (hf : Continuous f) (δ : ℝ) (hδ : 0 < δ) :
    ∃ p : MvPolynomial (Fin n) ℝ, ∀ x : K,
      f x - δ ≤ eval x.1 p ∧ eval x.1 p ≤ f x := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (polyMap K).range (polyMap_sep K) (fun x => f x - δ / 2)
    (hf.sub continuous_const) (δ / 2) (by positivity)
  obtain ⟨p, hp⟩ := g.property
  refine ⟨p, fun x => ?_⟩
  have hx := hg x
  rw [← hp] at hx
  change ‖eval x.1 p - (f x - δ / 2)‖ < δ / 2 at hx
  rw [Real.norm_eq_abs, abs_lt] at hx
  constructor <;> linarith [hx.1, hx.2]

theorem solution {n m N : ℕ} (P : SignSymRat.Hierarchy.SRFO n m N)
    [NeZero N] (hN : 2 ≤ N) (hA : P.Assumption11) :
    ∀ ε : ℝ, 0 < ε → ∀ i : Fin N, i ≠ 0 →
      ∃ h : MvPolynomial (Fin n) ℝ, ∀ x ∈ P.K,
        eval x (P.p i) / eval x (P.q i) - ε / ((N - 1 : ℕ) : ℝ) ≤ eval x h ∧
        eval x h ≤ eval x (P.p i) / eval x (P.q i) := by
  intro ε hε i hi
  have hNm1 : 0 < (N - 1 : ℕ) := by omega
  have hδ : 0 < ε / ((N - 1 : ℕ) : ℝ) := div_pos hε (by exact_mod_cast hNm1)
  let f : P.K → ℝ := fun x => eval x.1 (P.p i) / eval x.1 (P.q i)
  have hf : Continuous f := by
    exact ((MvPolynomial.continuous_eval (P.p i)).comp continuous_subtype_val).div
      ((MvPolynomial.continuous_eval (P.q i)).comp continuous_subtype_val)
      (fun x => ne_of_gt (hA.2 i x.1 x.2))
  obtain ⟨h, hh⟩ := polynomial_approx_below P.K hA.1 f hf _ hδ
  exact ⟨h, fun x hx => hh ⟨x, hx⟩⟩
