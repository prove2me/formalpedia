-- Prove2me | solution 1 for Gleason.exists_frame_of_latitudes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:32:32.164411+00:00
-- url     : https://prove2.me/submissions/0fbc5af1-ae8b-4f4b-9340-e1e716eae7f6

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Theorems.hex_f6.hex_1c.Thm_Gleason_coe_orthonormalBasisOfTriple
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
public import Theorems.hex_b1.hex_f6.Thm_Gleason_colMatrix_mul_conjTranspose_of_orthonormalBasis
public import Theorems.hex_53.hex_65.Thm_Gleason_exists_unit_orthogonal
public import Theorems.hex_1b.hex_21.Thm_Gleason_orthonormal_cross
attribute [local simp] Gleason.coe_orthonormalBasisOfTriple
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace
open Gleason
namespace Gleason
theorem _root_.solution {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1) :
    ∃ q : Fin 3 → EuclideanSpace ℝ (Fin 3), Orthonormal ℝ q ∧ (∀ j, q j ∈ northern p) ∧
      latitude p (q 0) = a ∧ latitude p (q 1) = b ∧ latitude p (q 2) = c := by
  obtain ⟨e₁, he₁, hpe₁⟩ := exists_unit_orthogonal p
  obtain ⟨B, hB⟩ : ∃ B : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
      ⇑B = ![p, e₁, cross p e₁] :=
    ⟨orthonormalBasisOfTriple (orthonormal_cross hp he₁ hpe₁), coe_orthonormalBasisOfTriple _⟩
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3),
      v = WithLp.toLp 2 ![Real.sqrt a, Real.sqrt b, Real.sqrt c] := ⟨_, rfl⟩
  have hv1 : ‖v‖ = 1 := by
    rw [hv, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ha, Real.sq_sqrt hb,
      Real.sq_sqrt hc, habc]
  obtain ⟨w, hw, hvw⟩ := exists_unit_orthogonal v
  obtain ⟨V, hV⟩ : ∃ V : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
      ⇑V = ![v, w, cross v w] :=
    ⟨orthonormalBasisOfTriple (orthonormal_cross hv1 hw hvw), coe_orthonormalBasisOfTriple _⟩
  have hV0 : V 0 = v := by rw [hV]; rfl
  have hB0 : B 0 = p := by rw [hB]; rfl
  have hinner : ∀ j k : Fin 3,
      ⟪∑ i, (V i) j • B i, ∑ i, (V i) k • B i⟫_ℝ = if j = k then 1 else 0 := by
    intro j k
    rw [B.orthonormal.inner_sum]
    have h := congrFun (congrFun (colMatrix_mul_conjTranspose_of_orthonormalBasis V) j) k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, colMatrix_apply, star_trivial,
      Matrix.one_apply] at h
    simpa [RCLike.conj_to_real] using h
  have hq : Orthonormal ℝ fun j : Fin 3 => ∑ i, (V i) j • B i := orthonormal_iff_ite.mpr hinner
  have hpq : ∀ j, ⟪p, ∑ i, (V i) j • B i⟫_ℝ = (V 0) j := by
    intro j
    rw [← hB0]
    exact B.orthonormal.inner_right_sum _ (Finset.mem_univ 0)
  have hv0 : ∀ j, 0 ≤ (V 0) j := by
    intro j
    rw [hV0, hv]
    fin_cases j <;> simp [Real.sqrt_nonneg]
  refine ⟨fun j => ∑ i, (V i) j • B i, hq, fun j => ⟨hq.norm_eq_one j, ?_⟩, ?_, ?_, ?_⟩
  · rw [hpq]; exact hv0 j
  · rw [latitude, hpq, hV0, hv]; simp [Real.sq_sqrt ha]
  · rw [latitude, hpq, hV0, hv]; simp [Real.sq_sqrt hb]
  · rw [latitude, hpq, hV0, hv]; simp [Real.sq_sqrt hc]
end Gleason
