-- Prove2me | solution 1 for UnstructuredDemand.C2.case2_linear_expansion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T16:07:35.034187+00:00
-- url     : https://prove2.me/submissions/6c01b749-3189-42c2-a46b-ba102672eaf1

import Mathlib
import Definitions.hex_6f.hex_22.Def_UnstructuredDemand_Asymptotics
import Definitions.hex_81.hex_8e.Def_UnstructuredDemand_Case1
import Definitions.hex_b6.hex_a0.Def_UnstructuredDemand_Case2
import Definitions.hex_f2.hex_c2.Def_UnstructuredDemand_Asymptotics_v2
import Theorems.hex_3f.hex_23.Thm_UnstructuredDemand_local_ulln
import Theorems.hex_3b.hex_f3.Thm_UnstructuredDemand_case2HHat_consistent
import Definitions.hex_a8.hex_2d.Def_UnstructuredDemand_Case2Influence

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.style.longLine false

open Set Filter Topology
namespace UnstructuredDemand.P7
/-- One-dimensional positivity propagation: if finitely many functions start positive
and satisfy `|φ_k'| ≤ L φ_k` as long as they are all positive, they stay positive. -/
lemma pos_propagation {K : Type*} [Fintype K] (φ φ' : K → ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hderiv : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (φ k) (φ' k t) t)
    (h0 : ∀ k, 0 < φ k 0)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, (∀ k, 0 < φ k t) → ∀ k, |φ' k t| ≤ L * φ k t) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, 0 < φ k t := by
  by_contra hcon
  push_neg at hcon
  set A : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ ∃ k, φ k t ≤ 0} with hA
  have hAne : A.Nonempty := by
    obtain ⟨t, ht, k, hk⟩ := hcon
    exact ⟨t, ht, k, hk⟩
  have hcont : ∀ k, ContinuousOn (φ k) (Icc (0 : ℝ) 1) :=
    fun k t ht => (hderiv k t ht).continuousAt.continuousWithinAt
  have hAclosed : IsClosed A := by
    have : A = ⋃ k, (Icc (0 : ℝ) 1 ∩ φ k ⁻¹' Iic 0) := by
      ext t; simp [hA, Set.mem_iUnion]
    rw [this]
    exact isClosed_iUnion_of_finite fun k =>
      (hcont k).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hAbdd : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
  set ts := sInf A with hts
  have hts_mem : ts ∈ A := hAclosed.csInf_mem hAne hAbdd
  obtain ⟨hts_I, k0, hk0⟩ := hts_mem
  have hpos_before : ∀ t ∈ Icc (0 : ℝ) 1, t < ts → ∀ k, 0 < φ k t := by
    intro t ht hlt k
    by_contra hk
    push_neg at hk
    exact absurd (csInf_le hAbdd ⟨ht, k, hk⟩) (not_le.2 hlt)
  have hts_pos : 0 < ts := by
    rcases eq_or_lt_of_le hts_I.1 with h | h
    · exfalso; rw [← h] at hk0; exact absurd (h0 k0) (not_lt.2 hk0)
    · exact h
  have hmono : ∀ k, φ k 0 ≤ φ k ts * Real.exp (L * ts) := by
    intro k
    set ψ : ℝ → ℝ := fun t => φ k t * Real.exp (L * t)
    have hsub : Icc (0 : ℝ) ts ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hts_I.2
    have hψd : ∀ t ∈ Icc (0 : ℝ) ts, HasDerivAt ψ
        (φ' k t * Real.exp (L * t) + φ k t * (Real.exp (L * t) * L)) t := by
      intro t ht
      have h1 := hderiv k t (hsub ht)
      have h2 : HasDerivAt (fun t => Real.exp (L * t)) (Real.exp (L * t) * L) t := by
        have := ((hasDerivAt_id t).const_mul L).exp
        simpa [mul_comm] using this
      exact h1.mul h2
    have hmon : MonotoneOn ψ (Icc (0 : ℝ) ts) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 ts)
        (fun t ht => (hψd t ht).continuousAt.continuousWithinAt) ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact (hψd t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hψd t (Ioo_subset_Icc_self ht)).deriv]
        have htI : t ∈ Icc (0 : ℝ) 1 := hsub (Ioo_subset_Icc_self ht)
        have hp := hpos_before t htI ht.2
        have hb := hbound t htI hp k
        have hE := Real.exp_pos (L * t)
        have : -(L * φ k t) ≤ φ' k t := by
          have := neg_abs_le (φ' k t); linarith
        nlinarith
    have := hmon ⟨le_rfl, hts_pos.le⟩ ⟨hts_pos.le, le_rfl⟩ hts_pos.le
    simpa [ψ] using this
  have := hmono k0
  have hE := Real.exp_pos (L * ts)
  have h00 := h0 k0
  nlinarith
end UnstructuredDemand.P7
open Filter Topology Set
namespace UnstructuredDemand.P7
variable {d J : ℕ}
/-- Inside coordinates of a vector indexed by `Fin (J+1)` (the last one is outside). -/
def sIn (σ : Vec (J + 1)) : Vec J := fun j => σ j.castSucc
/-- The covariance `diag(σ) - σσ'` of the inside choices. -/
noncomputable def Vof (σ : Vec (J + 1)) : Mat J J :=
  Matrix.diagonal (sIn σ) - outer (sIn σ) (sIn σ)
lemma sum_split (σ : Vec (J + 1)) : ∑ k, σ k = ∑ j, sIn σ j + σ (Fin.last J) := by
  rw [Fin.sum_univ_castSucc]; rfl
lemma quad_Vof (σ : Vec (J + 1)) (x : Vec J) :
    dotProduct x (Matrix.mulVec (Vof σ) x) =
      ∑ j, sIn σ j * x j ^ 2 - (∑ j, sIn σ j * x j) ^ 2 := by
  simp only [Vof, Matrix.sub_mulVec, dotProduct_sub, Matrix.mulVec_diagonal]
  have h2 : dotProduct x (Matrix.mulVec (outer (sIn σ) (sIn σ)) x) =
      (∑ j, sIn σ j * x j) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, outer, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h2]
  congr 1
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_diagonal]
  ring
lemma isUnit_Vof (σ : Vec (J + 1)) (hpos : ∀ k, 0 < σ k) (hsum : ∑ k, σ k = 1) :
    IsUnit (Vof σ) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have hlin : ∀ x y : Vec J, Matrix.mulVec (Vof σ) x - Matrix.mulVec (Vof σ) y =
      Matrix.mulVec (Vof σ) (x - y) := fun x y => (Matrix.mulVec_sub _ _ _).symm
  intro x y hxy
  by_contra hne
  have hz : x - y ≠ 0 := sub_ne_zero.2 hne
  set z := x - y
  have hVz : Matrix.mulVec (Vof σ) z = 0 := by rw [← hlin, hxy, sub_self]
  have hq := quad_Vof σ z
  rw [hVz, dotProduct_zero] at hq
  have hsIn : ∀ j, 0 < sIn σ j := fun j => hpos _
  have hS : ∑ j, sIn σ j = 1 - σ (Fin.last J) := by
    have := sum_split σ; linarith
  have hcs : (∑ j, sIn σ j * z j) ^ 2 ≤ (∑ j, sIn σ j) * ∑ j, sIn σ j * z j ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt (sIn σ j))
      (fun j => Real.sqrt (sIn σ j) * z j)
    have e1 : ∀ j, Real.sqrt (sIn σ j) * (Real.sqrt (sIn σ j) * z j) = sIn σ j * z j := by
      intro j; rw [← mul_assoc, Real.mul_self_sqrt (hsIn j).le]
    have e2 : ∀ j, Real.sqrt (sIn σ j) ^ 2 = sIn σ j := fun j => Real.sq_sqrt (hsIn j).le
    have e3 : ∀ j, (Real.sqrt (sIn σ j) * z j) ^ 2 = sIn σ j * z j ^ 2 := by
      intro j; rw [mul_pow, e2]
    simpa only [e1, e2, e3] using this
  have hpz : 0 < ∑ j, sIn σ j * z j ^ 2 := by
    obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
      by_contra h; push_neg at h; exact hz (funext h)
    refine lt_of_lt_of_le (mul_pos (hsIn j) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj)))) ?_
    exact Finset.single_le_sum (f := fun i => sIn σ i * z i ^ 2)
      (fun i _ => mul_nonneg (hsIn i).le (sq_nonneg _)) (Finset.mem_univ j)
  have hlast := hpos (Fin.last J)
  rw [hS] at hcs
  nlinarith
lemma W_mul_Vof_apply (W : Mat d J) (σ : Vec (J + 1)) (a : Fin d) (j : Fin J) :
    (W * Vof σ) a j = sIn σ j * (W a j - Matrix.mulVec W (sIn σ) a) := by
  simp only [Matrix.mul_apply, Vof, Matrix.sub_apply, Matrix.diagonal_apply, outer,
    Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun x _ => by ring
lemma WV_of_unit (Jm : Mat J d) (σ : Vec (J + 1)) (hV : IsUnit (Vof σ)) :
    Jm.transpose * (Vof σ)⁻¹ * Vof σ = Jm.transpose := by
  have hdet : IsUnit (Vof σ).det := (Matrix.isUnit_iff_isUnit_det _).1 hV
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
/-- `W V = Jᵀ` gives `∂_a σ_j = σ_j (W_{aj} - (W σ)_a)`. -/
lemma grad_inside (Jm : Mat J d) (W : Mat d J) (σ : Vec (J + 1))
    (hWV : W * Vof σ = Jm.transpose) (a : Fin d) (j : Fin J) :
    Jm j a = sIn σ j * (W a j - Matrix.mulVec W (sIn σ) a) := by
  have := congrFun (congrFun hWV a) j
  rw [Matrix.transpose_apply, W_mul_Vof_apply] at this
  exact this.symm
lemma mulVec_eq_sum (W : Mat d J) (v : Vec J) (a : Fin d) :
    Matrix.mulVec W v a = ∑ j, v j * W a j := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _
/-- The outside-option gradient: `∂_a σ_0 = -σ_0 (W σ)_a`. -/
lemma grad_outside (Jm : Mat J d) (W : Mat d J) (σ : Vec (J + 1))
    (hWV : W * Vof σ = Jm.transpose)
    (hsum : ∑ k, σ k = 1) (a : Fin d) (gl : ℝ) (hgl : ∑ j, Jm j a + gl = 0) :
    gl = -(σ (Fin.last J) * Matrix.mulVec W (sIn σ) a) := by
  have hS : ∑ j, sIn σ j = 1 - σ (Fin.last J) := by have := sum_split σ; linarith
  have h1 : ∑ j, Jm j a = ∑ j, sIn σ j * W a j - (∑ j, sIn σ j) *
      Matrix.mulVec W (sIn σ) a := by
    rw [Finset.sum_congr rfl fun j _ => grad_inside Jm W σ hWV a j]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [h1, hS, ← mulVec_eq_sum] at hgl
  linarith
/-- The likelihood score `Σ_k (c_k/σ_k) ∇σ_k` equals `W (c_in - σ_in)`. -/
lemma score_identity (Jm : Mat J d) (W : Mat d J) (σ : Vec (J + 1))
    (hWV : W * Vof σ = Jm.transpose)
    (hpos : ∀ k, σ k ≠ 0) (c : Vec (J + 1)) (hc : ∑ k, c k = 1)
    (grad : Fin (J + 1) → Vec d) (hin : ∀ j a, grad j.castSucc a = Jm j a)
    (hout : ∀ a, grad (Fin.last J) a = -(σ (Fin.last J) * Matrix.mulVec W (sIn σ) a)) :
    (∑ k, (c k / σ k) • grad k) = Matrix.mulVec W (sIn c - sIn σ) := by
  funext a
  rw [Finset.sum_apply, Fin.sum_univ_castSucc]
  simp only [Pi.smul_apply, smul_eq_mul, hin, hout]
  have hc' : ∑ j, sIn c j + c (Fin.last J) = 1 := by have := sum_split c; linarith
  have e1 : ∀ j : Fin J, c j.castSucc / σ j.castSucc * Jm j a
      = sIn c j * (W a j - Matrix.mulVec W (sIn σ) a) := by
    intro j
    rw [grad_inside Jm W σ hWV a j]
    simp only [sIn]
    field_simp [hpos j.castSucc]
  rw [Finset.sum_congr rfl fun j _ => e1 j]
  have e2 : c (Fin.last J) / σ (Fin.last J) * -(σ (Fin.last J) * Matrix.mulVec W (sIn σ) a) =
      -(c (Fin.last J) * Matrix.mulVec W (sIn σ) a) := by
    field_simp [hpos (Fin.last J)]
  rw [e2]
  have e3 : ∑ j, sIn c j * (W a j - Matrix.mulVec W (sIn σ) a) =
      ∑ j, sIn c j * W a j - (∑ j, sIn c j) * Matrix.mulVec W (sIn σ) a := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [e3]
  have e4 : Matrix.mulVec W (sIn c - sIn σ) a = ∑ j, sIn c j * W a j -
      Matrix.mulVec W (sIn σ) a := by
    rw [Matrix.mulVec_sub, Pi.sub_apply, mulVec_eq_sum]
  rw [e4]
  have : ∑ j, sIn c j = 1 - c (Fin.last J) := by linarith
  rw [this]
  ring
end UnstructuredDemand.P7
open Filter Topology Set
namespace UnstructuredDemand.P7
variable {d J : ℕ}
/-- The inside-coordinate projection as a continuous linear map. -/
noncomputable def sInL (J : ℕ) : Vec (J + 1) →L[ℝ] Vec J :=
  ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (J + 1) => ℝ) j.castSucc)
lemma sInL_apply (σ : Vec (J + 1)) : sInL J σ = sIn σ := rfl
lemma jacobian_sIn (σ : Vec d → Vec (J + 1)) (g : Vec d) (hd : DifferentiableAt ℝ σ g)
    (j : Fin J) (a : Fin d) :
    jacobian (fun g => sIn (σ g)) g j a = fderiv ℝ σ g (Pi.single a 1) j.castSucc := by
  have h : HasFDerivAt (fun g => sIn (σ g)) ((sInL J).comp (fderiv ℝ σ g)) g :=
    (sInL J).hasFDerivAt.comp g hd.hasFDerivAt
  unfold jacobian
  rw [h.fderiv]
  rfl
lemma fderiv_component (σ : Vec d → Vec (J + 1)) (g : Vec d) (hd : DifferentiableAt ℝ σ g)
    (k : Fin (J + 1)) (v : Vec d) :
    fderiv ℝ (fun g => σ g k) g v = fderiv ℝ σ g v k := by
  have h : HasFDerivAt (fun g => σ g k)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (J + 1) => ℝ) k).comp
        (fderiv ℝ σ g)) g :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (J + 1) => ℝ) k).hasFDerivAt.comp g
      hd.hasFDerivAt
  rw [h.fderiv]
  rfl
lemma gradient_component (σ : Vec d → Vec (J + 1)) (g : Vec d) (hd : DifferentiableAt ℝ σ g)
    (k : Fin (J + 1)) (a : Fin d) :
    gradient (fun g => σ g k) g a = fderiv ℝ σ g (Pi.single a 1) k := by
  unfold gradient
  exact fderiv_component σ g hd k _
lemma fderiv_sum_zero (σ : Vec d → Vec (J + 1)) (B : Set (Vec d)) (hBo : IsOpen B)
    (hsum : ∀ g ∈ B, ∑ k, σ g k = 1) (g : Vec d) (hg : g ∈ B) (hd : DifferentiableAt ℝ σ g)
    (v : Vec d) : ∑ k, fderiv ℝ σ g v k = 0 := by
  set L : Vec (J + 1) →L[ℝ] ℝ := ∑ k, ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (J + 1) => ℝ) k
  have hL : ∀ x, L x = ∑ k, x k := by
    intro x; simp [L, ContinuousLinearMap.sum_apply]
  have h1 : HasFDerivAt (fun g => L (σ g)) (L.comp (fderiv ℝ σ g)) g :=
    L.hasFDerivAt.comp g hd.hasFDerivAt
  have h2 : HasFDerivAt (fun g => L (σ g)) (0 : Vec d →L[ℝ] ℝ) g := by
    refine (hasFDerivAt_const (1 : ℝ) g).congr_of_eventuallyEq ?_
    filter_upwards [hBo.mem_nhds hg] with x hx
    rw [hL]; exact hsum x hx
  have := congrArg (fun T : Vec d →L[ℝ] ℝ => T v) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply, hL] at this
  exact this
lemma fderiv_expand (T : Vec d →L[ℝ] Vec (J + 1)) (v : Vec d) (k : Fin (J + 1)) :
    T v k = ∑ a, v a * T (Pi.single a 1) k := by
  have hv : v = ∑ a, v a • (Pi.single a 1 : Vec d) := by
    funext b; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul, Finset.sum_apply]
/-- **Positivity on a convex neighbourhood.** If the choice probabilities are
differentiable, sum to one, are positive at `γ0`, and the weighted Jacobian
`W = σ̇' V⁻¹` stays bounded on a convex open set `B`, then they stay positive on `B`. -/
lemma pos_on_convex (σ : Vec d → Vec (J + 1)) (B : Set (Vec d)) (hBo : IsOpen B)
    (hBc : Convex ℝ B) (γ0 : Vec d) (h0B : γ0 ∈ B)
    (hdiff : ∀ g ∈ B, DifferentiableAt ℝ σ g) (hsum : ∀ g ∈ B, ∑ k, σ g k = 1)
    (hpos0 : ∀ k, 0 < σ γ0 k) (Wb : ℝ)
    (hW : ∀ g ∈ B, ∀ a j, |((jacobian (fun g => sIn (σ g)) g).transpose *
      (Vof (σ g))⁻¹) a j| ≤ Wb) :
    ∀ g ∈ B, ∀ k, 0 < σ g k := by
  intro g hg
  set v := g - γ0
  set c : ℝ → Vec d := fun t => γ0 + t • v
  have hcB : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ B := fun t ht => hBc.add_smul_sub_mem h0B hg ht
  have hc_deriv : ∀ t, HasDerivAt c v t := by
    intro t
    have h := ((hasDerivAt_id t).smul_const v).const_add γ0
    simp only [one_smul, id] at h
    exact h
  set L : ℝ := 2 * d * |Wb| * ‖v‖
  have hL : 0 ≤ L := by positivity
  have key := pos_propagation (fun k t => σ (c t) k) (fun k t => fderiv ℝ σ (c t) v k) L hL
    (fun k t ht => by
      have h := (hdiff (c t) (hcB t ht)).hasFDerivAt.comp_hasDerivAt t (hc_deriv t)
      exact (hasDerivAt_pi.1 h) k)
    (fun k => by simpa [c] using hpos0 k)
    (fun t ht hpos k => by
      set s := σ (c t)
      have hd := hdiff (c t) (hcB t ht)
      set Jm := jacobian (fun g => sIn (σ g)) (c t)
      set W := Jm.transpose * (Vof s)⁻¹
      have hV := isUnit_Vof s hpos (hsum _ (hcB t ht))
      have hWV : W * Vof s = Jm.transpose := WV_of_unit Jm s hV
      have hWb : ∀ a j, |W a j| ≤ |Wb| := fun a j => (hW (c t) (hcB t ht) a j).trans (le_abs_self _)
      have hsIn_le : ∑ l, sIn s l ≤ 1 := by
        have := sum_split s; have := hsum _ (hcB t ht); have := hpos (Fin.last J); linarith
      have hu : ∀ a, |Matrix.mulVec W (sIn s) a| ≤ |Wb| := by
        intro a
        rw [mulVec_eq_sum]
        calc |∑ l, sIn s l * W a l| ≤ ∑ l, |sIn s l * W a l| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ l, sIn s l * |Wb| := Finset.sum_le_sum fun l _ => by
              rw [abs_mul, abs_of_pos (show (0:ℝ) < sIn s l from hpos _)]
              exact mul_le_mul_of_nonneg_left (hWb a l) (hpos _).le
          _ = (∑ l, sIn s l) * |Wb| := by rw [Finset.sum_mul]
          _ ≤ 1 * |Wb| := mul_le_mul_of_nonneg_right hsIn_le (abs_nonneg _)
          _ = |Wb| := one_mul _
      have hgrad : ∀ a, |fderiv ℝ σ (c t) (Pi.single a 1) k| ≤ 2 * |Wb| * s k := by
        intro a
        induction k using Fin.lastCases with
        | last =>
          have hsum0 := fderiv_sum_zero σ B hBo hsum (c t) (hcB t ht) hd (Pi.single a 1)
          rw [Fin.sum_univ_castSucc] at hsum0
          have hJ : ∀ j, Jm j a = fderiv ℝ σ (c t) (Pi.single a 1) j.castSucc :=
            fun j => jacobian_sIn σ (c t) hd j a
          have hgl := grad_outside Jm W s hWV (hsum _ (hcB t ht)) a
            (fderiv ℝ σ (c t) (Pi.single a 1) (Fin.last J))
            (by simpa only [hJ] using hsum0)
          rw [hgl, abs_neg, abs_mul, abs_of_pos (hpos _)]
          have := hu a
          have hp := hpos (Fin.last J)
          nlinarith [abs_nonneg Wb]
        | cast j =>
          rw [show fderiv ℝ σ (c t) (Pi.single a 1) j.castSucc = Jm j a from
            (jacobian_sIn σ (c t) hd j a).symm, grad_inside Jm W s hWV a j, abs_mul,
            abs_of_pos (show (0:ℝ) < sIn s j from hpos _)]
          have h1 : |W a j - Matrix.mulVec W (sIn s) a| ≤ 2 * |Wb| := by
            have := abs_sub (W a j) (Matrix.mulVec W (sIn s) a)
            linarith [hWb a j, hu a]
          have hp : 0 < sIn s j := hpos _
          calc sIn s j * |W a j - Matrix.mulVec W (sIn s) a| ≤ sIn s j * (2 * |Wb|) :=
                mul_le_mul_of_nonneg_left h1 hp.le
            _ = 2 * |Wb| * s j.castSucc := by simp only [sIn]; ring
      show |fderiv ℝ σ (c t) v k| ≤ L * σ (c t) k
      rw [fderiv_expand]
      have hva : ∀ a, |v a| ≤ ‖v‖ := fun a => by
        have := norm_le_pi_norm v a; rwa [Real.norm_eq_abs] at this
      calc |∑ a, v a * fderiv ℝ σ (c t) (Pi.single a 1) k|
          ≤ ∑ a, |v a * fderiv ℝ σ (c t) (Pi.single a 1) k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : Fin d, ‖v‖ * (2 * |Wb| * s k) := Finset.sum_le_sum fun a _ => by
            rw [abs_mul]
            exact mul_le_mul (hva a) (hgrad a) (abs_nonneg _) (norm_nonneg _)
        _ = L * σ (c t) k := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, L, s]
            ring)
  have := key 1 ⟨zero_le_one, le_rfl⟩
  intro k
  simpa [c, v] using this k
end UnstructuredDemand.P7
open Filter Topology MeasureTheory
namespace UnstructuredDemand.P7
variable {X : Type*} [MeasurableSpace X] {d : ℕ}
/-- The `k`-th point on the ray from `g` in direction `e_l`. -/
noncomputable def stepv (g : Vec d) (l : Fin d) (k : ℕ) : Vec d :=
  g + ((k : ℝ) + 1)⁻¹ • (Pi.single l 1 : Vec d)
open Classical in
/-- Difference-quotient surrogate of the directional derivative `∂_l f(g, x)`; it is
measurable in `x` whenever every `f g'` (`g' ∈ N`) is. -/
noncomputable def dq (N : Set (Vec d)) (f : Vec d → X → ℝ) (g : Vec d) (l : Fin d) (x : X) : ℝ :=
  limsup (fun k : ℕ => if stepv g l k ∈ N then
    ((k : ℝ) + 1) * (f (stepv g l k) x - f g x) else 0) atTop
lemma measurable_dq (N : Set (Vec d)) (f : Vec d → X → ℝ) (hf : ∀ g ∈ N, Measurable (f g))
    (g : Vec d) (hg : g ∈ N) (l : Fin d) : Measurable (dq N f g l) := by
  classical
  refine Measurable.limsup (fun k => ?_)
  split_ifs with h
  · exact measurable_const.mul ((hf _ h).sub (hf g hg))
  · exact measurable_const
lemma tendsto_stepv (g : Vec d) (l : Fin d) : Tendsto (stepv g l) atTop (𝓝 g) := by
  have h : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [one_div] using this
  have := (h.smul_const (Pi.single l 1 : Vec d)).const_add g
  unfold stepv
  simpa using this
lemma dq_eq (N : Set (Vec d)) (hN : IsOpen N) (f : Vec d → X → ℝ) (g : Vec d) (hg : g ∈ N)
    (l : Fin d) (x : X) (hd : DifferentiableAt ℝ (fun g' => f g' x) g) :
    dq N f g l x = fderiv ℝ (fun g' => f g' x) g (Pi.single l 1) := by
  classical
  set v : Vec d := Pi.single l 1
  have hh : HasDerivAt (fun t : ℝ => f (g + t • v) x) (fderiv ℝ (fun g' => f g' x) g v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => g + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add g
    have h2 : HasFDerivAt (fun g' => f g' x) (fderiv ℝ (fun g' => f g' x) g) (g + (0:ℝ) • v) := by
      simpa using hd.hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  have hslope := hh.tendsto_slope_zero
  have ht : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
    · have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [one_div] using this
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; positivity
  have hcomp := hslope.comp ht
  have hev : ∀ᶠ k in atTop, stepv g l k ∈ N := (tendsto_stepv g l) (hN.mem_nhds hg)
  apply Tendsto.limsup_eq
  refine hcomp.congr' ?_
  filter_upwards [hev] with k hk
  rw [if_pos hk]
  simp only [Function.comp_apply, zero_smul, add_zero, zero_add, smul_eq_mul, inv_inv, stepv, v]
end UnstructuredDemand.P7
open Filter Topology Set MeasureTheory
namespace UnstructuredDemand.P7
variable {d J dObs : ℕ}
/-- Jacobian of the inside choice probabilities. -/
noncomputable def Jf (pFun : Vec d → Vec dObs → Vec (J + 1)) (g : Vec d) (y : Vec dObs) : Mat J d :=
  jacobian (fun g => sIn (pFun g y)) g
/-- The weighted Jacobian `W = σ̇' V⁻¹`. -/
noncomputable def Wf (pFun : Vec d → Vec dObs → Vec (J + 1)) (g : Vec d) (y : Vec dObs) : Mat d J :=
  (Jf pFun g y).transpose * (Vof (pFun g y))⁻¹
/-- The smooth score `W (c_in - σ_in)`. -/
noncomputable def sTil (pFun : Vec d → Vec dObs → Vec (J + 1)) (g : Vec d)
    (x : Vec dObs × Vec (J + 1)) : Vec d :=
  Matrix.mulVec (Wf pFun g x.1) (sIn x.2 - sIn (pFun g x.1))
/-- Surrogate Jacobian via difference quotients. -/
noncomputable def Jsur (N : Set (Vec d)) (pFun : Vec d → Vec dObs → Vec (J + 1)) (g : Vec d)
    (y : Vec dObs) : Mat J d :=
  fun j a => dq N (fun g y => pFun g y j.castSucc) g a y
noncomputable def Wsur (N : Set (Vec d)) (pFun : Vec d → Vec dObs → Vec (J + 1)) (g : Vec d)
    (y : Vec dObs) : Mat d J :=
  (Jsur N pFun g y).transpose * (Vof (pFun g y))⁻¹
noncomputable def sSur (N : Set (Vec d)) (pFun : Vec d → Vec dObs → Vec (J + 1)) (g : Vec d)
    (x : Vec dObs × Vec (J + 1)) : Vec d :=
  Matrix.mulVec (Wsur N pFun g x.1) (sIn x.2 - sIn (pFun g x.1))
noncomputable def DSsur (N : Set (Vec d)) (pFun : Vec d → Vec dObs → Vec (J + 1)) (g : Vec d)
    (x : Vec dObs × Vec (J + 1)) : Mat d d :=
  fun a b => dq N (fun g x => sSur N pFun g x a) g b x
/-- `Q = J' V⁻¹ J`, surrogate version. -/
noncomputable def Qsur (N : Set (Vec d)) (pFun : Vec d → Vec dObs → Vec (J + 1)) (g : Vec d)
    (y : Vec dObs) : Mat d d :=
  Wsur N pFun g y * Jsur N pFun g y
/-- `∂_b W_{aj}` surrogate. -/
noncomputable def DWsur (N : Set (Vec d)) (pFun : Vec d → Vec dObs → Vec (J + 1)) (g : Vec d)
    (y : Vec dObs) (a : Fin d) (j : Fin J) (b : Fin d) : ℝ :=
  dq N (fun g y => Wsur N pFun g y a j) g b y
section Meas
variable {Y : Type*} [MeasurableSpace Y]
lemma measurable_det_of {n : ℕ} (A : Y → Mat n n) (hA : ∀ i j, Measurable (fun y => A y i j)) :
    Measurable (fun y => (A y).det) := by
  have hA' : Measurable (fun y => (fun i j => A y i j : Fin n → Fin n → ℝ)) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => hA i j
  have hc : Continuous (fun M : Fin n → Fin n → ℝ => (Matrix.of M).det) :=
    Continuous.matrix_det continuous_id
  exact hc.measurable.comp hA'
lemma measurable_adj_of {n : ℕ} (A : Y → Mat n n) (hA : ∀ i j, Measurable (fun y => A y i j))
    (i j : Fin n) : Measurable (fun y => (A y).adjugate i j) := by
  have hA' : Measurable (fun y => (fun i j => A y i j : Fin n → Fin n → ℝ)) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => hA i j
  have hc : Continuous (fun M : Fin n → Fin n → ℝ => (Matrix.of M).adjugate i j) :=
    (continuous_apply_apply i j).comp (Continuous.matrix_adjugate continuous_id)
  exact hc.measurable.comp hA'
lemma measurable_inv_of {n : ℕ} (A : Y → Mat n n) (hA : ∀ i j, Measurable (fun y => A y i j))
    (i j : Fin n) : Measurable (fun y => (A y)⁻¹ i j) := by
  have : (fun y => (A y)⁻¹ i j) = fun y => ((A y).det)⁻¹ * (A y).adjugate i j := by
    funext y
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  rw [this]
  exact ((measurable_det_of A hA).inv).mul (measurable_adj_of A hA i j)
lemma measurable_mul_of {m n k : ℕ} (A : Y → Mat m n) (B : Y → Mat n k)
    (hA : ∀ i j, Measurable (fun y => A y i j)) (hB : ∀ i j, Measurable (fun y => B y i j))
    (i j) : Measurable (fun y => (A y * B y) i j) := by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun l _ => (hA i l).mul (hB l j)
lemma measurable_mulVec_of {m n : ℕ} (A : Y → Mat m n) (v : Y → Vec n)
    (hA : ∀ i j, Measurable (fun y => A y i j)) (hv : ∀ j, Measurable (fun y => v y j))
    (i) : Measurable (fun y => Matrix.mulVec (A y) (v y) i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun l _ => (hA i l).mul (hv l)
end Meas
section Surr
variable (N : Set (Vec d)) (pFun : Vec d → Vec dObs → Vec (J + 1))
  (hpm : ∀ g ∈ N, Measurable (pFun g))
include hpm
lemma meas_p (g : Vec d) (hg : g ∈ N) (k : Fin (J + 1)) : Measurable (fun y => pFun g y k) :=
  (measurable_pi_apply k).comp (hpm g hg)
lemma meas_Jsur (g : Vec d) (hg : g ∈ N) (j : Fin J) (a : Fin d) :
    Measurable (fun y => Jsur N pFun g y j a) :=
  measurable_dq N (fun g y => pFun g y j.castSucc) (fun g' hg' => meas_p N pFun hpm g' hg' _) g hg a
lemma meas_Vof (g : Vec d) (hg : g ∈ N) (i j : Fin J) :
    Measurable (fun y => Vof (pFun g y) i j) := by
  simp only [Vof, Matrix.sub_apply, Matrix.diagonal_apply, outer, sIn]
  refine Measurable.sub ?_ ((meas_p N pFun hpm g hg _).mul (meas_p N pFun hpm g hg _))
  split_ifs with h
  · exact meas_p N pFun hpm g hg _
  · exact measurable_const
lemma meas_Wsur (g : Vec d) (hg : g ∈ N) (a : Fin d) (j : Fin J) :
    Measurable (fun y => Wsur N pFun g y a j) :=
  measurable_mul_of _ _ (fun i j => meas_Jsur N pFun hpm g hg j i)
    (measurable_inv_of _ (meas_Vof N pFun hpm g hg)) a j
lemma meas_Qsur (g : Vec d) (hg : g ∈ N) (a b : Fin d) :
    Measurable (fun y => Qsur N pFun g y a b) :=
  measurable_mul_of _ _ (meas_Wsur N pFun hpm g hg) (meas_Jsur N pFun hpm g hg) a b
lemma meas_sSur (g : Vec d) (hg : g ∈ N) (a : Fin d) :
    Measurable (fun x : Vec dObs × Vec (J + 1) => sSur N pFun g x a) := by
  refine measurable_mulVec_of (fun x : Vec dObs × Vec (J + 1) => Wsur N pFun g x.1)
    (fun x => sIn x.2 - sIn (pFun g x.1))
    (fun i j => (meas_Wsur N pFun hpm g hg i j).comp measurable_fst) (fun j => ?_) a
  exact ((measurable_pi_apply _).comp measurable_snd).sub
    ((meas_p N pFun hpm g hg _).comp measurable_fst)
lemma meas_DSsur (g : Vec d) (hg : g ∈ N) (a b : Fin d) :
    Measurable (fun x : Vec dObs × Vec (J + 1) => DSsur N pFun g x a b) :=
  measurable_dq N (fun g x => sSur N pFun g x a) (fun g' hg' => meas_sSur N pFun hpm g' hg' a) g hg b
lemma meas_DWsur (g : Vec d) (hg : g ∈ N) (a : Fin d) (j : Fin J) (b : Fin d) :
    Measurable (fun y => DWsur N pFun g y a j b) :=
  measurable_dq N (fun g y => Wsur N pFun g y a j) (fun g' hg' => meas_Wsur N pFun hpm g' hg' a j) g hg b
end Surr
section Agree
variable (N : Set (Vec d)) (hN : IsOpen N) (pFun : Vec d → Vec dObs → Vec (J + 1))
include hN
lemma Jsur_eq (y : Vec dObs) (hy : ∀ g ∈ N, DifferentiableAt ℝ (fun g => pFun g y) g)
    (g : Vec d) (hg : g ∈ N) : Jsur N pFun g y = Jf pFun g y := by
  funext j a
  have hd := hy g hg
  simp only [Jsur, Jf]
  rw [dq_eq N hN _ g hg a y ((differentiableAt_pi.1 hd) j.castSucc), jacobian_sIn _ g hd,
    fderiv_component _ g hd]
lemma Wsur_eq (y : Vec dObs) (hy : ∀ g ∈ N, DifferentiableAt ℝ (fun g => pFun g y) g)
    (g : Vec d) (hg : g ∈ N) : Wsur N pFun g y = Wf pFun g y := by
  simp only [Wsur, Wf, Jsur_eq N hN pFun y hy g hg]
lemma sSur_eq (x : Vec dObs × Vec (J + 1))
    (hy : ∀ g ∈ N, DifferentiableAt ℝ (fun g => pFun g x.1) g)
    (g : Vec d) (hg : g ∈ N) : sSur N pFun g x = sTil pFun g x := by
  simp only [sSur, sTil, Wsur_eq N hN pFun x.1 hy g hg]
lemma Qsur_eq (y : Vec dObs) (hy : ∀ g ∈ N, DifferentiableAt ℝ (fun g => pFun g y) g)
    (g : Vec d) (hg : g ∈ N) : Qsur N pFun g y = Wf pFun g y * Jf pFun g y := by
  simp only [Qsur, Wsur_eq N hN pFun y hy g hg, Jsur_eq N hN pFun y hy g hg]
lemma DSsur_eq (x : Vec dObs × Vec (J + 1))
    (hy : ∀ g ∈ N, DifferentiableAt ℝ (fun g => pFun g x.1) g)
    (hs : ∀ g ∈ N, DifferentiableAt ℝ (fun g => sTil pFun g x) g)
    (g : Vec d) (hg : g ∈ N) (a b : Fin d) :
    DSsur N pFun g x a b = fderiv ℝ (fun g => sTil pFun g x) g (Pi.single b 1) a := by
  have hev : (fun g => sSur N pFun g x a) =ᶠ[𝓝 g] (fun g => sTil pFun g x a) := by
    filter_upwards [hN.mem_nhds hg] with g' hg'
    rw [sSur_eq N hN pFun x hy g' hg']
  have hd : DifferentiableAt ℝ (fun g => sSur N pFun g x a) g :=
    (((differentiableAt_pi.1 (hs g hg)) a)).congr_of_eventuallyEq hev
  simp only [DSsur]
  rw [dq_eq N hN _ g hg b x hd, hev.fderiv_eq]
  have hc : HasFDerivAt (fun g => sTil pFun g x a)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) a).comp
        (fderiv ℝ (fun g => sTil pFun g x) g)) g :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) a).hasFDerivAt.comp g
      (hs g hg).hasFDerivAt
  rw [hc.fderiv]
  rfl
lemma DWsur_eq (y : Vec dObs) (hy : ∀ g ∈ N, DifferentiableAt ℝ (fun g => pFun g y) g)
    (hW : ∀ g ∈ N, DifferentiableAt ℝ (fun g => Wf pFun g y) g)
    (g : Vec d) (hg : g ∈ N) (a : Fin d) (j : Fin J) (b : Fin d) :
    DWsur N pFun g y a j b = fderiv ℝ (fun g => Wf pFun g y a j) g (Pi.single b 1) := by
  have hev : (fun g => Wsur N pFun g y a j) =ᶠ[𝓝 g] (fun g => Wf pFun g y a j) := by
    filter_upwards [hN.mem_nhds hg] with g' hg'
    rw [Wsur_eq N hN pFun y hy g' hg']
  have hd0 : DifferentiableAt ℝ (fun g => Wf pFun g y a j) g :=
    (differentiableAt_pi.1 ((differentiableAt_pi.1 (hW g hg)) a)) j
  have hd : DifferentiableAt ℝ (fun g => Wsur N pFun g y a j) g := hd0.congr_of_eventuallyEq hev
  simp only [DWsur]
  rw [dq_eq N hN _ g hg b y hd, hev.fderiv_eq]
end Agree
end UnstructuredDemand.P7
open Filter Topology Set
namespace UnstructuredDemand.P7
variable {d J dObs : ℕ}
lemma fderiv_pi_apply {ι : Type*} [Fintype ι] (F : Vec d → (ι → ℝ)) (g : Vec d)
    (hd : DifferentiableAt ℝ F g) (k : ι) (v : Vec d) :
    fderiv ℝ (fun g => F g k) g v = fderiv ℝ F g v k := by
  have h : HasFDerivAt (fun g => F g k)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k).comp (fderiv ℝ F g)) g :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k).hasFDerivAt.comp g hd.hasFDerivAt
  rw [h.fderiv]
  rfl
lemma abs_apply_le_opNorm {ι : Type*} [Fintype ι] (T : Vec d →L[ℝ] (ι → ℝ)) (b : Fin d) (k : ι) :
    |T (Pi.single b 1) k| ≤ ‖T‖ := by
  have h1 : |T (Pi.single b 1) k| ≤ ‖T (Pi.single b 1)‖ := by
    have := norm_le_pi_norm (T (Pi.single b 1)) k; rwa [Real.norm_eq_abs] at this
  refine h1.trans ((T.le_opNorm _).trans ?_)
  have : ‖(Pi.single b 1 : Vec d)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    by_cases h : i = b
    · subst h; simp
    · simp [Pi.single_apply, h]
  calc ‖T‖ * ‖(Pi.single b 1 : Vec d)‖ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = ‖T‖ := mul_one _
/-- Hypotheses describing one well-behaved observation `x = (y, c)`. -/
structure GoodObs (N : Set (Vec d)) (γ0 : Vec d) (pFun : Vec d → Vec dObs → Vec (J + 1))
    (x : Vec dObs × Vec (J + 1)) (DW Dσ : ℝ) : Prop where
  cp : ContDiffOn ℝ 2 (fun g => pFun g x.1) N
  cW : ∀ a j, ContDiffOn ℝ 1 (fun g => Wf pFun g x.1 a j) N
  sum1 : ∀ g ∈ N, ∑ k, pFun g x.1 k = 1
  pos0 : ∀ k, 0 < pFun γ0 x.1 k
  c01 : ∀ k, x.2 k = 0 ∨ x.2 k = 1
  csum : ∑ k, x.2 k = 1
  bp : ∀ g ∈ N, ‖pFun g x.1‖ ≤ Dσ
  bdp : ∀ g ∈ N, ‖fderiv ℝ (fun g => pFun g x.1) g‖ ≤ Dσ
  bW : ∀ g ∈ N, ∀ a j, |Wf pFun g x.1 a j| ≤ DW
  bdW : ∀ g ∈ N, ∀ a j b, |fderiv ℝ (fun g => Wf pFun g x.1 a j) g (Pi.single b 1)| ≤ DW
namespace GoodObs
variable {N : Set (Vec d)} {γ0 : Vec d} {pFun : Vec d → Vec dObs → Vec (J + 1)}
  {x : Vec dObs × Vec (J + 1)} {DW Dσ : ℝ}
lemma diffp (h : GoodObs N γ0 pFun x DW Dσ) (hN : IsOpen N) :
    ∀ g ∈ N, DifferentiableAt ℝ (fun g => pFun g x.1) g := fun g hg =>
  (h.cp.contDiffAt (hN.mem_nhds hg)).differentiableAt (by norm_num)
lemma diffW (h : GoodObs N γ0 pFun x DW Dσ) (hN : IsOpen N) (a : Fin d) (j : Fin J) :
    ∀ g ∈ N, DifferentiableAt ℝ (fun g => Wf pFun g x.1 a j) g := fun g hg =>
  ((h.cW a j).contDiffAt (hN.mem_nhds hg)).differentiableAt (by norm_num)
lemma diffWm (h : GoodObs N γ0 pFun x DW Dσ) (hN : IsOpen N) :
    ∀ g ∈ N, DifferentiableAt ℝ (fun g => Wf pFun g x.1) g := fun g hg =>
  differentiableAt_pi.2 fun a => differentiableAt_pi.2 fun j => h.diffW hN a j g hg
lemma pos (h : GoodObs N γ0 pFun x DW Dσ) (hN : IsOpen N) (B : Set (Vec d)) (hBo : IsOpen B)
    (hBc : Convex ℝ B) (hBN : B ⊆ N) (h0 : γ0 ∈ B) : ∀ g ∈ B, ∀ k, 0 < pFun g x.1 k :=
  pos_on_convex (fun g => pFun g x.1) B hBo hBc γ0 h0
    (fun g hg => h.diffp hN g (hBN hg)) (fun g hg => h.sum1 g (hBN hg)) h.pos0 DW
    (fun g hg a j => h.bW g (hBN hg) a j)
/-- On the positivity region the likelihood score equals the smooth score. -/
lemma score_eq (h : GoodObs N γ0 pFun x DW Dσ) (hN : IsOpen N) (g : Vec d) (hg : g ∈ N)
    (hpos : ∀ k, 0 < pFun g x.1 k) :
    (∑ k, (x.2 k / pFun g x.1 k) • gradient (fun g => pFun g x.1 k) g) = sTil pFun g x := by
  have hd := h.diffp hN g hg
  set σ := pFun g x.1
  have hV := isUnit_Vof σ hpos (h.sum1 g hg)
  have hWV := WV_of_unit (Jf pFun g x.1) σ hV
  refine score_identity (Jf pFun g x.1) (Wf pFun g x.1) σ hWV (fun k => (hpos k).ne') x.2 h.csum
    (fun k => gradient (fun g => pFun g x.1 k) g) ?_ ?_
  · intro j a
    rw [gradient_component _ g hd, Jf, jacobian_sIn _ g hd]
  · intro a
    have hsum0 := fderiv_sum_zero (fun g => pFun g x.1) N hN h.sum1 g hg hd (Pi.single a 1)
    rw [Fin.sum_univ_castSucc] at hsum0
    have hgl := grad_outside (Jf pFun g x.1) (Wf pFun g x.1) σ hWV (h.sum1 g hg) a
      (fderiv ℝ (fun g => pFun g x.1) g (Pi.single a 1) (Fin.last J))
      (by simpa only [Jf, jacobian_sIn _ g hd] using hsum0)
    rw [gradient_component _ g hd]
    exact hgl
/-- Derivative of the smooth score, entrywise. -/
lemma hasFDeriv_sTil (h : GoodObs N γ0 pFun x DW Dσ) (hN : IsOpen N) (g : Vec d) (hg : g ∈ N)
    (a : Fin d) :
    HasFDerivAt (fun g => sTil pFun g x a)
      (∑ j : Fin J, ((x.2 j.castSucc - pFun g x.1 j.castSucc) •
          fderiv ℝ (fun g => Wf pFun g x.1 a j) g -
        Wf pFun g x.1 a j • fderiv ℝ (fun g => pFun g x.1 j.castSucc) g)) g := by
  have hfun : (fun g => sTil pFun g x a) =
      fun g => ∑ j : Fin J, Wf pFun g x.1 a j * (x.2 j.castSucc - pFun g x.1 j.castSucc) := by
    funext g'
    simp only [sTil, Matrix.mulVec, dotProduct, Pi.sub_apply, sIn]
  rw [hfun]
  refine HasFDerivAt.fun_sum fun j _ => ?_
  have hW := (h.diffW hN a j g hg).hasFDerivAt
  have hp := ((differentiableAt_pi.1 (h.diffp hN g hg)) j.castSucc).hasFDerivAt
  have := hW.mul ((hasFDerivAt_const (x.2 j.castSucc) g).sub hp)
  refine this.congr_fderiv ?_
  ext v
  simp [smul_eq_mul]
  ring
lemma diff_sTil (h : GoodObs N γ0 pFun x DW Dσ) (hN : IsOpen N) :
    ∀ g ∈ N, DifferentiableAt ℝ (fun g => sTil pFun g x) g := fun g hg =>
  differentiableAt_pi.2 fun a => (h.hasFDeriv_sTil hN g hg a).differentiableAt
lemma fderiv_sTil_apply (h : GoodObs N γ0 pFun x DW Dσ) (hN : IsOpen N) (g : Vec d) (hg : g ∈ N)
    (a b : Fin d) :
    fderiv ℝ (fun g => sTil pFun g x) g (Pi.single b 1) a =
      ∑ j : Fin J, ((x.2 j.castSucc - pFun g x.1 j.castSucc) *
          fderiv ℝ (fun g => Wf pFun g x.1 a j) g (Pi.single b 1) -
        Wf pFun g x.1 a j * Jf pFun g x.1 j b) := by
  rw [← fderiv_pi_apply _ g (h.diff_sTil hN g hg) a, (h.hasFDeriv_sTil hN g hg a).fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Jf, jacobian_sIn _ g (h.diffp hN g hg), fderiv_pi_apply _ g (h.diffp hN g hg)]
lemma bound_DS (h : GoodObs N γ0 pFun x DW Dσ) (hN : IsOpen N) (g : Vec d) (hg : g ∈ N)
    (a b : Fin d) :
    |fderiv ℝ (fun g => sTil pFun g x) g (Pi.single b 1) a| ≤
      J * (DW * (1 + Dσ) + DW * Dσ) := by
  rw [h.fderiv_sTil_apply hN g hg a b]
  have hc : ∀ k, |x.2 k| ≤ 1 := fun k => by rcases h.c01 k with h0 | h0 <;> simp [h0]
  have hp : ∀ k, |pFun g x.1 k| ≤ Dσ := fun k => by
    have := norm_le_pi_norm (pFun g x.1) k
    rw [Real.norm_eq_abs] at this; exact this.trans (h.bp g hg)
  have hJ : ∀ j b, |Jf pFun g x.1 j b| ≤ Dσ := fun j b => by
    rw [Jf, jacobian_sIn _ g (h.diffp hN g hg)]
    exact (abs_apply_le_opNorm _ b _).trans (h.bdp g hg)
  calc |∑ j : Fin J, ((x.2 j.castSucc - pFun g x.1 j.castSucc) *
          fderiv ℝ (fun g => Wf pFun g x.1 a j) g (Pi.single b 1) -
        Wf pFun g x.1 a j * Jf pFun g x.1 j b)|
      ≤ ∑ j : Fin J, |((x.2 j.castSucc - pFun g x.1 j.castSucc) *
          fderiv ℝ (fun g => Wf pFun g x.1 a j) g (Pi.single b 1) -
        Wf pFun g x.1 a j * Jf pFun g x.1 j b)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin J, (DW * (1 + Dσ) + DW * Dσ) := Finset.sum_le_sum fun j _ => by
        have h1 := hc j.castSucc
        have h2 := hp j.castSucc
        have h3 := h.bdW g hg a j b
        have h4 := h.bW g hg a j
        have h5 := hJ j b
        have hDW : 0 ≤ DW := (abs_nonneg _).trans h4
        calc _ ≤ |x.2 j.castSucc - pFun g x.1 j.castSucc| *
              |fderiv ℝ (fun g => Wf pFun g x.1 a j) g (Pi.single b 1)| +
              |Wf pFun g x.1 a j| * |Jf pFun g x.1 j b| := by
              rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
          _ ≤ (1 + Dσ) * DW + DW * Dσ := by
              have : |x.2 j.castSucc - pFun g x.1 j.castSucc| ≤ 1 + Dσ :=
                (abs_sub _ _).trans (by linarith)
              have hA := abs_nonneg (fderiv ℝ (fun g => Wf pFun g x.1 a j) g (Pi.single b 1))
              have hB := abs_nonneg (Jf pFun g x.1 j b)
              have hC := abs_nonneg (Wf pFun g x.1 a j)
              have hDs : 0 ≤ Dσ := (abs_nonneg _).trans h2
              have e1 := mul_le_mul this h3 hA (by linarith)
              have e2 := mul_le_mul h4 h5 hB hDW
              linarith
          _ = DW * (1 + Dσ) + DW * Dσ := by ring
    _ = J * (DW * (1 + Dσ) + DW * Dσ) := by simp; ring
lemma contDiffOn_sTil (h : GoodObs N γ0 pFun x DW Dσ) :
    ContDiffOn ℝ 1 (fun g => sTil pFun g x) N := by
  refine contDiffOn_pi.2 fun a => ?_
  have hfun : (fun g => sTil pFun g x a) =
      fun g => ∑ j : Fin J, Wf pFun g x.1 a j * (x.2 j.castSucc - pFun g x.1 j.castSucc) := by
    funext g'
    simp only [sTil, Matrix.mulVec, dotProduct, Pi.sub_apply, sIn]
  rw [hfun]
  refine ContDiffOn.sum fun j _ => (h.cW a j).mul (contDiffOn_const.sub ?_)
  exact (contDiffOn_pi.1 (h.cp.of_le (by norm_num))) j.castSucc
lemma cont_DS (h : GoodObs N γ0 pFun x DW Dσ) (hN : IsOpen N) (a b : Fin d) :
    ContinuousOn (fun g => fderiv ℝ (fun g => sTil pFun g x) g (Pi.single b 1) a) N := by
  have hc := h.contDiffOn_sTil.continuousOn_fderiv_of_isOpen hN le_rfl
  have hev : Continuous (fun T : Vec d →L[ℝ] Vec d => T (Pi.single b 1) a) :=
    (continuous_apply a).comp (ContinuousLinearMap.apply ℝ (Vec d) (Pi.single b 1)).continuous
  exact hev.comp_continuousOn hc
lemma cont_J (h : GoodObs N γ0 pFun x DW Dσ) (hN : IsOpen N) (j : Fin J) (b : Fin d) :
    ContinuousOn (fun g => Jf pFun g x.1 j b) N := by
  have hc := h.cp.continuousOn_fderiv_of_isOpen hN (by norm_num)
  have hev : Continuous (fun T : Vec d →L[ℝ] Vec (J + 1) => T (Pi.single b 1) j.castSucc) :=
    (continuous_apply _).comp (ContinuousLinearMap.apply ℝ (Vec (J + 1)) (Pi.single b 1)).continuous
  refine (hev.comp_continuousOn hc).congr fun g hg => ?_
  simp only [Function.comp_apply, Jf]
  rw [jacobian_sIn _ g (h.diffp hN g hg)]
lemma cont_Q (h : GoodObs N γ0 pFun x DW Dσ) (hN : IsOpen N) (a b : Fin d) :
    ContinuousOn (fun g => (Wf pFun g x.1 * Jf pFun g x.1) a b) N := by
  simp only [Matrix.mul_apply]
  exact continuousOn_finset_sum _ fun j _ => (h.cW a j).continuousOn.mul (h.cont_J hN j b)
lemma bound_Q (h : GoodObs N γ0 pFun x DW Dσ) (hN : IsOpen N) (g : Vec d) (hg : g ∈ N)
    (a b : Fin d) : |(Wf pFun g x.1 * Jf pFun g x.1) a b| ≤ J * (DW * Dσ) := by
  simp only [Matrix.mul_apply]
  have hJ : ∀ j b, |Jf pFun g x.1 j b| ≤ Dσ := fun j b => by
    rw [Jf, jacobian_sIn _ g (h.diffp hN g hg)]
    exact (abs_apply_le_opNorm _ b _).trans (h.bdp g hg)
  calc |∑ j, Wf pFun g x.1 a j * Jf pFun g x.1 j b| ≤ ∑ j, |Wf pFun g x.1 a j * Jf pFun g x.1 j b| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin J, DW * Dσ := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (h.bW g hg a j) (hJ j b) (abs_nonneg _) ((abs_nonneg _).trans (h.bW g hg a j))
    _ = J * (DW * Dσ) := by simp
end GoodObs
end UnstructuredDemand.P7
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace UnstructuredDemand.P7
variable {Ω : Type*} [MeasurableSpace Ω] {dγ J dθ de dObs : ℕ}
section Rel
variable (E : Case2Experiment Ω dγ J dθ de dObs) (pFun : Vec dγ → Vec dObs → Vec (J + 1))
  (hrep : ∀ i g w, E.probability i g w = pFun g (E.obsState i w))
include hrep
lemma insideProbability_eq (i : ℕ) (g : Vec dγ) (w : Ω) :
    insideProbability E i g w = sIn (pFun g (E.obsState i w)) := by
  unfold insideProbability sIn; rw [hrep]
lemma insideJacobian_eq (i : ℕ) (g : Vec dγ) (w : Ω) :
    insideJacobian E i g w = Jf pFun g (E.obsState i w) := by
  unfold insideJacobian Jf
  congr 1
  funext x
  exact insideProbability_eq E pFun hrep i x w
lemma choiceCovariance_eq (i : ℕ) (g : Vec dγ) (w : Ω) :
    choiceCovariance E i g w = Vof (pFun g (E.obsState i w)) := by
  unfold choiceCovariance Vof; rw [insideProbability_eq E pFun hrep]
lemma wcj_eq (i : ℕ) (w : Ω) (g : Vec dγ) (q : Fin (dγ * J)) :
    weightedChoiceJacobian E i w g q =
      Wf pFun g (E.obsState i w) (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 := by
  unfold weightedChoiceJacobian Wf
  rw [insideJacobian_eq E pFun hrep, choiceCovariance_eq E pFun hrep]
lemma HHat_eq (n : ℕ) (w : Ω) :
    case2HHat E n w = matrixMean (fun i : Fin n =>
      Wf pFun (E.γHat n w) (E.obsState i w) * Jf pFun (E.γHat n w) (E.obsState i w)) := by
  unfold case2HHat Wf
  simp only [insideJacobian_eq E pFun hrep, choiceCovariance_eq E pFun hrep]
lemma H_eq (μ : Measure Ω) :
    case2H E μ = fun a b => ∫ w, (Wf pFun E.γ0 (E.obsState 0 w) *
      Jf pFun E.γ0 (E.obsState 0 w)) a b ∂μ := by
  unfold case2H Wf
  simp only [insideJacobian_eq E pFun hrep, choiceCovariance_eq E pFun hrep]
  rfl
lemma Lead_eq (n : ℕ) (w : Ω) :
    case2LeadingScore E n w = (Real.sqrt n) • vecMean (fun i : Fin n =>
      sTil pFun E.γ0 (E.obsState i w, E.choice i w)) := by
  unfold case2LeadingScore sTil Wf
  simp only [insideJacobian_eq E pFun hrep, choiceCovariance_eq E pFun hrep,
    insideProbability_eq E pFun hrep]
  rfl
lemma Score_eq (n : ℕ) (w : Ω) :
    case2Score E n w = vecMean (fun i : Fin n =>
      ∑ k, (E.choice i w k / pFun (E.γHat n w) (E.obsState i w) k) •
        gradient (fun g => pFun g (E.obsState i w) k) (E.γHat n w)) := by
  unfold case2Score
  simp only [hrep]
end Rel
/-- A dense-set argument: a continuous function equal to `c` on a dense subset of an
open set equals `c` on it. -/
lemma eqOn_of_dense {f : Vec dγ → ℝ} {N Q : Set (Vec dγ)} (hN : IsOpen N) (hQ : Dense Q)
    (hf : ContinuousOn f N) (c : ℝ) (hc : ∀ q ∈ Q ∩ N, f q = c) : ∀ g ∈ N, f g = c := by
  intro g hg
  have hcl : g ∈ closure (N ∩ Q) := hQ.open_subset_closure_inter hN hg
  haveI : (𝓝[N ∩ Q] g).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have ht : Tendsto f (𝓝[N ∩ Q] g) (𝓝 (f g)) :=
    ((hf g hg).mono inter_subset_left)
  have ht2 : Tendsto f (𝓝[N ∩ Q] g) (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (hc q ⟨hq.2, hq.1⟩).symm
  exact tendsto_nhds_unique ht ht2
/-- `|D|` is in `L^p` when `|D|^p` is integrable. -/
lemma memLp_abs_of_rpow {μ : Measure Ω} (D : Ω → ℝ) {p : ℝ} (hp : 0 < p)
    (h : Integrable (fun w => Real.rpow |D w| p) μ) :
    MemLp (fun w => |D w|) (ENNReal.ofReal p) μ := by
  have hm : AEStronglyMeasurable (fun w => |D w|) μ := by
    have h1 := h.aestronglyMeasurable
    have hc : Continuous (fun t : ℝ => Real.rpow t p⁻¹) := by
      exact Real.continuous_rpow_const (inv_nonneg.2 hp.le)
    have := hc.comp_aestronglyMeasurable h1
    refine this.congr (Eventually.of_forall fun w => ?_)
    simp only [Function.comp_apply]
    exact Real.rpow_rpow_inv (abs_nonneg _) hp.ne'
  rw [← integrable_norm_rpow_iff hm (by simpa using hp) ENNReal.ofReal_ne_top]
  refine h.congr (Eventually.of_forall fun w => ?_)
  simp [ENNReal.toReal_ofReal hp.le, abs_abs]
/-- Everything we use from Assumption 3, in unpacked form. -/
structure A3Pack (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) where
  pFun : Vec dγ → Vec dObs → Vec (J + 1)
  N : Set (Vec dγ)
  DW : ℕ → Ω → ℝ
  Dσ : ℕ → Ω → ℝ
  hrep : ∀ i g w, E.probability i g w = pFun g (E.obsState i w)
  hpm : ∀ g ∈ N, Measurable (pFun g)
  hNo : IsOpen N
  hγ0 : E.γ0 ∈ N
  good : ∀ i, ∀ᵐ w ∂μ, GoodObs N E.γ0 pFun (E.obsState i w, E.choice i w) (DW i w) (Dσ i w)
  hDW : MemLp (DW 0) 2 μ
  hDσ : MemLp (Dσ 0) 2 μ
  hξm : ∀ i, Measurable (fun w => (E.obsState i w, E.choice i w))
  hind : iIndepFun (fun i w => (E.obsState i w, E.choice i w)) μ
  hid : ∀ i, IdentDistrib (fun w => (E.obsState i w, E.choice i w))
    (fun w => (E.obsState 0 w, E.choice 0 w)) μ μ
  hcm : ∀ (i : ℕ) (A : Set Ω),
    MeasurableSet[MeasurableSpace.comap (E.obsState i) inferInstance] A →
      ∀ j : Fin (J + 1),
        (∫ w in A, E.choice i w j ∂μ) = ∫ w in A, E.probability i E.γ0 w j ∂μ
  hobs : ∀ i, Measurable (E.obsState i)
  hch : ∀ i, Measurable (E.choice i)
  hH : IsPositiveDefinite (case2H E μ)
theorem a3pack (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hA3 : Case2Assumption3 E μ) : Nonempty (A3Pack E μ) := by
  obtain ⟨_, _, _, _, _, hmeas, hind, hid, ⟨_, pFun, hfm, hrep⟩, hchoice, hpsum,
    hcm, ⟨N, hNo, hγN, hNΓ, hpos, _, ⟨Dσ, hDσ⟩, ⟨p, hp, ⟨DW, hDW⟩⟩⟩, hH⟩ := hA3
  have hrep' : ∀ i g w, E.probability i g w = pFun g (E.obsState i w) :=
    fun i g w => (hrep i g w).2
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense (Vec dγ)
  haveI : Countable ↥(Q ∩ N) := (hQc.mono inter_subset_left).to_subtype
  refine ⟨⟨pFun, N, fun i w => abs (DW i w), fun i w => abs (Dσ i w), hrep',
    fun g hg => (hfm g (hNΓ hg)).2, hNo, hγN, ?_, ?_, ?_,
    fun i => (hmeas i).1.prodMk (hmeas i).2, hind, fun i => (hid i).symm, hcm,
    fun i => (hmeas i).1, fun i => (hmeas i).2, hH⟩⟩
  · intro i
    have h5 : ∀ᵐ w ∂μ, ∀ q : ↥(Q ∩ N), ∑ k, E.probability i q w k = 1 :=
      ae_all_iff.2 fun q => hpsum i q (hNΓ q.2.2)
    filter_upwards [(hDσ i).2, (hDW i).2, hchoice i, hpos i E.γ0 hγN, h5] with w h1 h2 h3 h4 h5
    set y := E.obsState i w
    have hf : (fun g => E.probability i g w) = fun g => pFun g y := funext fun g => hrep' i g w
    have hcp : ContDiffOn ℝ 2 (fun g => pFun g y) N := by rw [← hf]; exact h1.2.1
    have hWfun : ∀ a j, (fun g => Wf pFun g y a j) =
        fun g => weightedChoiceJacobian E i w g (finProdFinEquiv (a, j)) := by
      intro a j; funext g
      rw [wcj_eq E pFun hrep', Equiv.symm_apply_apply]
    have hWd : ∀ g ∈ N, DifferentiableAt ℝ (weightedChoiceJacobian E i w) g := fun g hg =>
      (h2.2.1.contDiffAt (hNo.mem_nhds hg)).differentiableAt (by norm_num)
    refine ⟨hcp, fun a j => ?_, ?_, ?_, fun k => (h3.1 k), h3.2, ?_, ?_, ?_, ?_⟩
    · rw [hWfun a j]
      exact contDiffOn_pi.1 h2.2.1 _
    · refine eqOn_of_dense hNo hQd ?_ 1 fun q hq => ?_
      · exact continuousOn_finset_sum _ fun k _ =>
          (contDiffOn_pi.1 hcp k).continuousOn
      · have := h5 ⟨q, hq⟩
        simpa [hrep'] using this
    · intro k; have := h4 k; rwa [hrep'] at this
    · intro g hg
      have := (h1.2.2 g hg).1
      simp only [hrep'] at this
      exact this.trans (le_abs_self _)
    · intro g hg
      have := (h1.2.2 g hg).2.1
      simp only [hrep'] at this
      exact this.trans (le_abs_self _)
    · intro g hg a j
      have := (h2.2.2 g hg).1
      have h0 := norm_le_pi_norm (weightedChoiceJacobian E i w g) (finProdFinEquiv (a, j))
      rw [Real.norm_eq_abs] at h0
      have e : weightedChoiceJacobian E i w g (finProdFinEquiv (a, j)) = Wf pFun g y a j := by
        rw [wcj_eq E pFun hrep', Equiv.symm_apply_apply]
      rw [e] at h0
      exact h0.trans (this.trans (le_abs_self _))
    · intro g hg a j b
      rw [hWfun a j, fderiv_pi_apply _ g (hWd g hg)]
      exact (abs_apply_le_opNorm _ b _).trans (((h2.2.2 g hg).2).trans (le_abs_self _))
  · have h := memLp_abs_of_rpow (DW 0) (by linarith) (hDW 0).1
    refine h.mono_exponent ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal hp.le
  · have h := memLp_abs_of_rpow (Dσ 0) (by norm_num) (hDσ 0).1
    simpa using h
end UnstructuredDemand.P7
open Filter MeasureTheory Topology
open scoped ENNReal
namespace UnstructuredDemand.P7
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
lemma wp1_mono {P Q : ℕ → Ω → Prop} (hPQ : ∀ n w, P n w → Q n w)
    (hP : WithProbabilityOne μ P) : WithProbabilityOne μ Q := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hP (fun n => zero_le)
    (fun n => measure_mono fun w hw => fun h => hw (hPQ n w h))
lemma wp1_and {P Q : ℕ → Ω → Prop} (hP : WithProbabilityOne μ P) (hQ : WithProbabilityOne μ Q) :
    WithProbabilityOne μ (fun n w => P n w ∧ Q n w) := by
  have h := hP.add hQ
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => zero_le)
    (fun n => ?_)
  refine (measure_mono fun w hw => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_setOf_eq, not_and_or] at hw
  exact hw
lemma wp1_ae {R : Ω → Prop} (hR : ∀ᵐ w ∂μ, R w) : WithProbabilityOne μ (fun _ w => R w) := by
  have h0 : μ {w | ¬ R w} = 0 := ae_iff.1 hR
  unfold WithProbabilityOne
  simp only [h0]
  exact tendsto_const_nhds
lemma wp1_eventually {P Q : ℕ → Ω → Prop} (hPQ : ∀ᶠ n in atTop, ∀ w, P n w → Q n w)
    (hP : WithProbabilityOne μ P) : WithProbabilityOne μ Q := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hP
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [hPQ] with n hn
  exact measure_mono fun w hw => fun h => hw (hn w h)
lemma wp1_true : WithProbabilityOne μ (fun (_ : ℕ) (_ : Ω) => True) := by
  unfold WithProbabilityOne; simp
/-- Convergence in probability gives closeness with probability tending to one. -/
lemma wp1_of_tim {E : Type*} [NormedAddCommGroup E] (f : ℕ → Ω → E) (g : Ω → E)
    (h : TendstoInMeasure μ f atTop g) (ε : ℝ) (hε : 0 < ε) :
    WithProbabilityOne μ (fun n w => ‖f n w - g w‖ < ε) := by
  have := tendstoInMeasure_iff_dist.1 h (ε / 2) (by positivity)
  have h2 : ∀ n, μ {w | ¬ ‖f n w - g w‖ < ε} ≤ μ {w | ε / 2 ≤ dist (f n w) (g w)} := by
    intro n
    refine measure_mono fun w hw => ?_
    simp only [Set.mem_setOf_eq, not_lt] at hw ⊢
    rw [dist_eq_norm]; linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun n => zero_le) h2
lemma tim_of_wp1 {E : Type*} [NormedAddCommGroup E] (f : ℕ → Ω → E) (g : Ω → E)
    (h : ∀ ε > 0, WithProbabilityOne μ (fun n w => ‖f n w - g w‖ < ε)) :
    TendstoInMeasure μ f atTop g := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have := h ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun n => zero_le)
    (fun n => measure_mono fun w hw => ?_)
  simp only [Set.mem_setOf_eq, not_lt] at hw ⊢
  rwa [dist_eq_norm] at hw
lemma stochLittleO_one_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : ℕ → Ω → E) :
    StochLittleO μ X (fun _ => 1) ↔ ∀ ε > 0, WithProbabilityOne μ (fun n w => ‖X n w‖ < ε) := by
  unfold StochLittleO
  simp only [inv_one, one_smul]
  constructor
  · intro h ε hε
    simpa using wp1_of_tim X (fun _ => 0) h ε hε
  · intro h
    exact tim_of_wp1 X (fun _ => 0) (fun ε hε => by simpa using h ε hε)
lemma wp1_forall {ι : Type*} [Fintype ι] (P : ι → ℕ → Ω → Prop)
    (h : ∀ a, WithProbabilityOne μ (P a)) : WithProbabilityOne μ (fun n w => ∀ a, P a n w) := by
  have hs : Tendsto (fun n => ∑ a, μ {w | ¬ P a n w}) atTop (𝓝 (∑ _a : ι, (0 : ℝ≥0∞))) :=
    tendsto_finset_sum _ fun a _ => h a
  rw [Finset.sum_const_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun n => zero_le)
    (fun n => ?_)
  have : {w | ¬ ∀ a, P a n w} = ⋃ a, {w | ¬ P a n w} := by
    ext w; simp
  rw [this]
  exact measure_iUnion_fintype_le μ _
end UnstructuredDemand.P7
open Filter Topology Set MeasureTheory ProbabilityTheory Finset
namespace UnstructuredDemand.P7
variable {Ω : Type*} [MeasurableSpace Ω] {dγ J dθ de dObs : ℕ}
lemma integrable_prod_of_memLp {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun w => f w * g w) μ := by
  refine Integrable.mono' ((hf.integrable_sq.add hg.integrable_sq).div_const 2)
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have := two_mul_le_add_sq |f w| |g w|
  simp only [sq_abs] at this
  simp only [Pi.add_apply]
  linarith
lemma matrixMean_apply {m n k : ℕ} (A : Fin k → Mat m n) (a : Fin m) (b : Fin n) :
    matrixMean A a b = (k : ℝ)⁻¹ * ∑ i, A i a b := by
  simp [matrixMean, Matrix.smul_apply, Matrix.sum_apply]
lemma vecMean_apply {d n : ℕ} (x : Fin n → Vec d) (a : Fin d) :
    vecMean x a = (n : ℝ)⁻¹ * ∑ i, x i a := by
  simp [vecMean, Finset.sum_apply]
variable (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) [IsProbabilityMeasure μ]
/-- Entrywise consistency of the sample information matrix at a consistent `γ̂`. -/
theorem HHat_consistent_pack (P : A3Pack E μ)
    (hγ : ∀ ε > 0, WithProbabilityOne μ (fun n w => ‖E.γHat n w - E.γ0‖ < ε))
    (a b : Fin dγ) (ε : ℝ) (hε : 0 < ε) :
    WithProbabilityOne μ (fun n w => |case2HHat E n w a b - case2H E μ a b| < ε) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 P.hNo E.γ0 P.hγ0
  set ξ : ℕ → Ω → Vec dObs × Vec (J + 1) := fun i w => (E.obsState i w, E.choice i w)
  set Φ : Vec dγ → Vec dObs × Vec (J + 1) → ℝ := fun g x => Qsur P.N P.pFun g x.1 a b
  have hΦm : ∀ g ∈ P.N, Measurable (Φ g) := fun g hg =>
    (meas_Qsur P.N P.pFun P.hpm g hg a b).comp measurable_fst
  have hD : Integrable (fun w => (J : ℝ) * (P.DW 0 w * P.Dσ 0 w)) μ :=
    (integrable_prod_of_memLp P.hDW P.hDσ).const_mul _
  have hcont : ∀ i, ∀ᵐ w ∂μ, ContinuousOn (fun g => Φ g (ξ i w)) P.N := by
    intro i
    filter_upwards [P.good i] with w hw
    refine (hw.cont_Q P.hNo a b).congr fun g hg => ?_
    simp only [Φ, ξ]
    rw [Qsur_eq P.N P.hNo P.pFun _ (hw.diffp P.hNo) g hg]
  have hbound : ∀ᵐ w ∂μ, ∀ g ∈ P.N, |Φ g (ξ 0 w)| ≤ J * (P.DW 0 w * P.Dσ 0 w) := by
    filter_upwards [P.good 0] with w hw g hg
    simp only [Φ, ξ]
    rw [Qsur_eq P.N P.hNo P.pFun _ (hw.diffp P.hNo) g hg]
    exact hw.bound_Q P.hNo g hg a b
  obtain ⟨δ, hδ, hU⟩ := local_ulln μ ξ P.hξm P.hind P.hid P.N P.hNo E.γ0 P.hγ0 Φ hΦm _ hD hcont
    hbound (ε / 2) (by positivity)
  have hHab : case2H E μ a b = ∫ w, Φ E.γ0 (ξ 0 w) ∂μ := by
    rw [H_eq E P.pFun P.hrep]
    refine integral_congr_ae ?_
    filter_upwards [P.good 0] with w hw
    simp only [Φ, ξ]
    rw [Qsur_eq P.N P.hNo P.pFun _ (hw.diffp P.hNo) E.γ0 P.hγ0]
  have hall := wp1_and (wp1_and hU (hγ (min δ r) (lt_min hδ hr))) (wp1_ae (ae_all_iff.2 P.good))
  refine wp1_mono (fun n w ⟨⟨hU', hγ'⟩, hgood⟩ => ?_) hall
  have hγN : E.γHat n w ∈ P.N := hball (by
    rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hγ' (min_le_right _ _))
  have hH : case2HHat E n w a b = (n : ℝ)⁻¹ * ∑ i ∈ range n, Φ (E.γHat n w) (ξ i w) := by
    rw [HHat_eq E P.pFun P.hrep, matrixMean_apply]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun i => Φ (E.γHat n w) (ξ i w))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Φ, ξ]
    rw [Qsur_eq P.N P.hNo P.pFun _ ((hgood i).diffp P.hNo) _ hγN]
  rw [hH, hHab]
  have := hU' (E.γHat n w) (lt_of_lt_of_le hγ' (min_le_left _ _))
  linarith
/-- Consistency of the sample information matrix `Ĥ` (platform form). -/
theorem HHat_consistent (hA3 : Case2Assumption3 E μ)
    (hγ : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0) (fun _ ↦ 1)) :
    StochLittleOMatrix μ (fun n w ↦ case2HHat E n w - case2H E μ) (fun _ ↦ 1) := by
  obtain ⟨P⟩ := a3pack E μ hA3
  have hγ' := (stochLittleO_one_iff (μ := μ) _).1 hγ
  intro a b
  refine (stochLittleO_one_iff (μ := μ) _).2 fun ε hε => ?_
  refine wp1_mono (fun n w h => ?_) (HHat_consistent_pack E μ P hγ' a b ε hε)
  simpa [Matrix.sub_apply, Real.norm_eq_abs] using h
end UnstructuredDemand.P7
open Filter Topology Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
namespace UnstructuredDemand.P7
variable {Ω : Type*} [MeasurableSpace Ω] {dγ J dθ de dObs : ℕ}
lemma GoodObs.p0_bounds {d J dObs : ℕ} {N : Set (Vec d)} {γ0 : Vec d}
    {pFun : Vec d → Vec dObs → Vec (J + 1)} {x : Vec dObs × Vec (J + 1)} {DW Dσ : ℝ}
    (h : GoodObs N γ0 pFun x DW Dσ) (hγ0 : γ0 ∈ N) (k : Fin (J + 1)) :
    0 < pFun γ0 x.1 k ∧ pFun γ0 x.1 k ≤ 1 :=
  ⟨h.pos0 k, by
    rw [← h.sum1 γ0 hγ0]
    exact Finset.single_le_sum (fun l _ => (h.pos0 l).le) (Finset.mem_univ k)⟩
lemma GoodObs.abs_resid_le {d J dObs : ℕ} {N : Set (Vec d)} {γ0 : Vec d}
    {pFun : Vec d → Vec dObs → Vec (J + 1)} {x : Vec dObs × Vec (J + 1)} {DW Dσ : ℝ}
    (h : GoodObs N γ0 pFun x DW Dσ) (hγ0 : γ0 ∈ N) (k : Fin (J + 1)) :
    |x.2 k - pFun γ0 x.1 k| ≤ 1 := by
  obtain ⟨h1, h2⟩ := h.p0_bounds hγ0 k
  rw [abs_le]
  rcases h.c01 k with hc | hc <;> rw [hc] <;> constructor <;> linarith
variable (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) [IsProbabilityMeasure μ]
lemma cond_mean_gen {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (F s c : Ω → ℝ)
    (hFm : StronglyMeasurable[m] F) (hsm : StronglyMeasurable[m] s) (hcm : Measurable c)
    (hFi : Integrable F μ) (hcb : ∀ᵐ w ∂μ, ‖c w‖ ≤ 1) (hsb : ∀ᵐ w ∂μ, ‖s w‖ ≤ 1)
    (hset : ∀ A, MeasurableSet[m] A → ∫ w in A, c w ∂μ = ∫ w in A, s w ∂μ) :
    ∫ w, F w * c w ∂μ = ∫ w, F w * s w ∂μ := by
  have hci : Integrable c μ := Integrable.of_bound hcm.aestronglyMeasurable 1 hcb
  have hsi : Integrable s μ := Integrable.of_bound (hsm.mono hm).aestronglyMeasurable 1 hsb
  have hFc : Integrable (F * c) μ := by
    refine hFi.norm.mono' (hFi.aestronglyMeasurable.mul hci.aestronglyMeasurable) ?_
    filter_upwards [hcb] with w hw
    rw [Pi.mul_apply, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hw
  have heq : s =ᵐ[μ] μ[c | m] :=
    ae_eq_condExp_of_forall_setIntegral_eq hm hci (fun A _ _ => hsi.integrableOn)
      (fun A hA _ => (hset A hA).symm) hsm.aestronglyMeasurable
  calc ∫ w, F w * c w ∂μ = ∫ w, (μ[F * c | m]) w ∂μ := (integral_condExp hm).symm
    _ = ∫ w, (F * μ[c | m]) w ∂μ :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hFm hFc hci)
    _ = ∫ w, F w * s w ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [heq] with w hw
        simp [hw]
/-- Conditional mean restriction of Assumption 3(iv), integrated against a function of
the observed state. -/
lemma cond_mean (P : A3Pack E μ) (i : ℕ) (F : Vec dObs → ℝ) (hF : Measurable F)
    (hFi : Integrable (fun w => F (E.obsState i w)) μ) (j : Fin (J + 1)) :
    ∫ w, F (E.obsState i w) * E.choice i w j ∂μ =
      ∫ w, F (E.obsState i w) * P.pFun E.γ0 (E.obsState i w) j ∂μ := by
  refine cond_mean_gen (m := MeasurableSpace.comap (E.obsState i) inferInstance) μ
    (P.hobs i).comap_le _ _ _ (hF.comp (comap_measurable (E.obsState i))).stronglyMeasurable
    (((measurable_pi_apply j).comp (P.hpm _ P.hγ0)).comp
      (comap_measurable (E.obsState i))).stronglyMeasurable
    ((measurable_pi_apply j).comp (P.hch i)) hFi ?_ ?_ ?_
  · filter_upwards [P.good i] with w hw
    have h := hw.c01 j
    simp only at h
    rcases h with h | h <;> simp [h]
  · filter_upwards [P.good i] with w hw
    obtain ⟨h1, h2⟩ := hw.p0_bounds P.hγ0 j
    simp only at h1 h2
    rw [Real.norm_eq_abs, abs_of_pos h1]; exact h2
  · intro A hA
    have := P.hcm i A hA j
    simp only [P.hrep] at this
    exact this
lemma obs_identDistrib (P : A3Pack E μ) (i : ℕ) :
    IdentDistrib (E.obsState i) (E.obsState 0) μ μ :=
  (P.hid i).comp measurable_fst
lemma W_integrable (P : A3Pack E μ) (i : ℕ) (a : Fin dγ) (j : Fin J) :
    Integrable (fun w => Wsur P.N P.pFun E.γ0 (E.obsState i w) a j) μ := by
  have hm := meas_Wsur P.N P.pFun P.hpm E.γ0 P.hγ0 a j
  have h0 : Integrable (fun w => Wsur P.N P.pFun E.γ0 (E.obsState 0 w) a j) μ := by
    refine (P.hDW.integrable one_le_two).mono' (hm.comp (P.hobs 0)).aestronglyMeasurable ?_
    filter_upwards [P.good 0] with w hw
    rw [Real.norm_eq_abs, Wsur_eq P.N P.hNo P.pFun _ (hw.diffp P.hNo) E.γ0 P.hγ0]
    exact hw.bW E.γ0 P.hγ0 a j
  exact ((obs_identDistrib E μ P i).comp hm).integrable_iff.2 h0
lemma sSur_expand (P : A3Pack E μ) (x : Vec dObs × Vec (J + 1)) (a : Fin dγ) :
    sSur P.N P.pFun E.γ0 x a = ∑ j : Fin J, (Wsur P.N P.pFun E.γ0 x.1 a j * x.2 j.castSucc -
      Wsur P.N P.pFun E.γ0 x.1 a j * P.pFun E.γ0 x.1 j.castSucc) := by
  simp only [sSur, Matrix.mulVec, dotProduct, sIn, Pi.sub_apply, mul_sub]
lemma Y_mean_zero (P : A3Pack E μ) (i : ℕ) (a : Fin dγ) :
    ∫ w, sSur P.N P.pFun E.γ0 (E.obsState i w, E.choice i w) a ∂μ = 0 := by
  have hWm := fun j => meas_Wsur P.N P.pFun P.hpm E.γ0 P.hγ0 a j
  have hint1 : ∀ j : Fin J, Integrable (fun w => Wsur P.N P.pFun E.γ0 (E.obsState i w) a j *
      E.choice i w j.castSucc) μ := by
    intro j
    refine (W_integrable E μ P i a j).norm.mono'
      ((W_integrable E μ P i a j).aestronglyMeasurable.mul
        ((measurable_pi_apply _).comp (P.hch i)).aestronglyMeasurable) ?_
    filter_upwards [P.good i] with w hw
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    have h := hw.c01 j.castSucc
    simp only at h
    rcases h with h | h <;> simp [h]
  have hint2 : ∀ j : Fin J, Integrable (fun w => Wsur P.N P.pFun E.γ0 (E.obsState i w) a j *
      P.pFun E.γ0 (E.obsState i w) j.castSucc) μ := by
    intro j
    refine (W_integrable E μ P i a j).norm.mono'
      ((W_integrable E μ P i a j).aestronglyMeasurable.mul
        (((measurable_pi_apply _).comp (P.hpm _ P.hγ0)).comp (P.hobs i)).aestronglyMeasurable) ?_
    filter_upwards [P.good i] with w hw
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    obtain ⟨h1, h2⟩ := hw.p0_bounds P.hγ0 j.castSucc
    simp only at h1 h2
    rw [Real.norm_eq_abs, abs_of_pos h1]; exact h2
  have hexp : (fun w => sSur P.N P.pFun E.γ0 (E.obsState i w, E.choice i w) a) =
      fun w => ∑ j : Fin J, (Wsur P.N P.pFun E.γ0 (E.obsState i w) a j * E.choice i w j.castSucc -
        Wsur P.N P.pFun E.γ0 (E.obsState i w) a j * P.pFun E.γ0 (E.obsState i w) j.castSucc) := by
    funext w; rw [sSur_expand E μ P]
  have hsum := integral_finsetSum (μ := μ) (Finset.univ : Finset (Fin J))
    (f := fun j w => Wsur P.N P.pFun E.γ0 (E.obsState i w) a j * E.choice i w j.castSucc -
        Wsur P.N P.pFun E.γ0 (E.obsState i w) a j * P.pFun E.γ0 (E.obsState i w) j.castSucc)
    (fun j _ => (hint1 j).sub (hint2 j))
  rw [hexp, hsum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_sub (hint1 j) (hint2 j),
    cond_mean E μ P i _ (hWm j) (W_integrable E μ P i a j) j.castSucc, sub_self]
lemma Y_memLp (P : A3Pack E μ) (i : ℕ) (a : Fin dγ) :
    MemLp (fun w => sSur P.N P.pFun E.γ0 (E.obsState i w, E.choice i w) a) 2 μ := by
  have hm := meas_sSur P.N P.pFun P.hpm E.γ0 P.hγ0 a
  have h0 : MemLp (fun w => sSur P.N P.pFun E.γ0 (E.obsState 0 w, E.choice 0 w) a) 2 μ := by
    refine (P.hDW.const_mul (J : ℝ)).of_le (hm.comp (P.hξm 0)).aestronglyMeasurable ?_
    filter_upwards [P.good 0] with w hw
    rw [sSur_expand E μ P, Real.norm_eq_abs, Real.norm_eq_abs]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans ?_ (le_abs_self _))
    calc ∑ j : Fin J, |Wsur P.N P.pFun E.γ0 (E.obsState 0 w) a j * E.choice 0 w j.castSucc -
          Wsur P.N P.pFun E.γ0 (E.obsState 0 w) a j * P.pFun E.γ0 (E.obsState 0 w) j.castSucc|
        ≤ ∑ _j : Fin J, P.DW 0 w := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← mul_sub, abs_mul, Wsur_eq P.N P.hNo P.pFun _ (hw.diffp P.hNo) E.γ0 P.hγ0]
          have h1 := hw.bW E.γ0 P.hγ0 a j
          have h2 := hw.abs_resid_le P.hγ0 j.castSucc
          calc |Wf P.pFun E.γ0 (E.obsState 0 w) a j| *
                |E.choice 0 w j.castSucc - P.pFun E.γ0 (E.obsState 0 w) j.castSucc|
              ≤ |Wf P.pFun E.γ0 (E.obsState 0 w) a j| * 1 :=
                mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
            _ ≤ P.DW 0 w := by rw [mul_one]; exact h1
      _ = (J : ℝ) * P.DW 0 w := by simp
  exact ((P.hid i).comp hm).memLp_iff.2 h0
/-- The leading score is bounded in probability: it is eventually below any sequence
tending to infinity, with probability tending to one. -/
theorem Lead_bounded (P : A3Pack E μ) (C : ℕ → ℝ) (hC : Tendsto C atTop atTop) :
    WithProbabilityOne μ (fun n w => ‖case2LeadingScore E n w‖ ≤ C n) := by
  have hcoord : ∀ a : Fin dγ,
      WithProbabilityOne μ (fun n w => |case2LeadingScore E n w a| ≤ C n) := by
    intro a
    set Y : ℕ → Ω → ℝ := fun i w => sSur P.N P.pFun E.γ0 (E.obsState i w, E.choice i w) a
      with hYdef
    have hm := meas_sSur P.N P.pFun P.hpm E.γ0 P.hγ0 a
    have hY2 : ∀ i, MemLp (Y i) 2 μ := fun i => Y_memLp E μ P i a
    have hY0 : ∀ i, ∫ w, Y i w ∂μ = 0 := fun i => Y_mean_zero E μ P i a
    have hindY : ∀ i k, i ≠ k → IndepFun (Y i) (Y k) μ := fun i k hik =>
      (P.hind.comp (fun _ x => sSur P.N P.pFun E.γ0 x a) (fun _ => hm)).indepFun hik
    set v : ℝ := Var[Y 0; μ] with hv
    set S : ℕ → Ω → ℝ := fun n w => ∑ i ∈ range n, Y i w with hS
    have hS2 : ∀ n, MemLp (S n) 2 μ := fun n => by
      have := memLp_finsetSum' (range n) (fun i _ => hY2 i)
      convert this using 1
      ext w; simp [hS]
    have hSmean : ∀ n, ∫ w, S n w ∂μ = 0 := fun n => by
      simp only [hS]
      rw [integral_finsetSum _ (fun i _ => (hY2 i).integrable one_le_two)]
      simp [hY0]
    have hSvar : ∀ n, Var[S n; μ] = n * v := fun n => by
      have h1 : Var[∑ i ∈ range n, Y i; μ] = ∑ i ∈ range n, Var[Y i; μ] :=
        IndepFun.variance_sum (fun i _ => hY2 i) (fun i _ k _ hik => hindY i k hik)
      have h2 : S n = ∑ i ∈ range n, Y i := by ext w; simp [hS]
      rw [h2, h1]
      have h3 : ∀ i ∈ range n, Var[Y i; μ] = v := fun i _ =>
        ((P.hid i).comp hm).variance_eq
      rw [Finset.sum_congr rfl h3]
      simp
    have hLead : ∀ᵐ w ∂μ, ∀ n, case2LeadingScore E n w a =
        Real.sqrt n * ((n : ℝ)⁻¹ * S n w) := by
      filter_upwards [ae_all_iff.2 P.good] with w hw n
      rw [Lead_eq E P.pFun P.hrep, Pi.smul_apply, smul_eq_mul, vecMean_apply]
      congr 2
      show _ = ∑ i ∈ range n, Y i w
      rw [← Fin.sum_univ_eq_sum_range (fun i => Y i w)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hYdef]
      rw [sSur_eq P.N P.hNo P.pFun _ ((hw i).diffp P.hNo) E.γ0 P.hγ0]
    have hbound : ∀ᶠ n in atTop, μ {w | ¬ |case2LeadingScore E n w a| ≤ C n} ≤
        ENNReal.ofReal (v / C n ^ 2) := by
      filter_upwards [hC.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hCn hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
      have hcheb := meas_ge_le_variance_div_sq (hS2 n) (c := C n * Real.sqrt n) (by positivity)
      rw [hSvar n, hSmean n] at hcheb
      have hval : (n : ℝ) * v / (C n * Real.sqrt n) ^ 2 = v / C n ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hn'.le]; field_simp
      rw [hval] at hcheb
      refine le_trans (measure_mono_ae ?_) hcheb
      filter_upwards [hLead] with w hw hbad'
      have hbad : C n < |Real.sqrt n * ((n : ℝ)⁻¹ * S n w)| := by
        have : ¬ |case2LeadingScore E n w a| ≤ C n := hbad'
        rw [hw n, not_le] at this
        exact this
      show C n * Real.sqrt n ≤ |S n w - 0|
      rw [sub_zero]
      have he : Real.sqrt n * ((n : ℝ)⁻¹ * S n w) = S n w / Real.sqrt n := by
        rw [eq_div_iff hsq.ne']
        calc Real.sqrt n * ((n : ℝ)⁻¹ * S n w) * Real.sqrt n
            = (Real.sqrt n * Real.sqrt n) * (n : ℝ)⁻¹ * S n w := by ring
          _ = S n w := by rw [Real.mul_self_sqrt hn'.le, mul_inv_cancel₀ hn'.ne', one_mul]
      rw [he, abs_div, abs_of_pos hsq, lt_div_iff₀ hsq] at hbad
      exact hbad.le
    have hlim : Tendsto (fun n => ENNReal.ofReal (v / C n ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => v / C n ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (n := 2) two_ne_zero).comp hC)
      have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
      rw [ENNReal.ofReal_zero] at h2
      exact h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun n => zero_le) hbound
  refine wp1_eventually ?_ (wp1_forall _ hcoord)
  filter_upwards [hC.eventually_ge_atTop 0] with n hn w hw
  exact (pi_norm_le_iff_of_nonneg hn).2 fun a => by rw [Real.norm_eq_abs]; exact hw a
theorem Lead_bounded' (hA3 : Case2Assumption3 E μ) (C : ℕ → ℝ) (hC : Tendsto C atTop atTop) :
    WithProbabilityOne μ (fun n w => ‖case2LeadingScore E n w‖ ≤ C n) := by
  obtain ⟨P⟩ := a3pack E μ hA3
  exact Lead_bounded E μ P C hC
end UnstructuredDemand.P7
open Filter Topology
open scoped MatrixOrder
namespace UnstructuredDemand.P7
section
open scoped Matrix.Norms.L2Operator
lemma continuousOn_cfc_sqrt (d : ℕ) :
    ContinuousOn (CFC.sqrt : Matrix (Fin d) (Fin d) ℝ → _) {a | 0 ≤ a} :=
  CFC.continuousOn_sqrt
end
variable {d : ℕ}
lemma posDef_iff (A : Mat d d) : IsPositiveDefinite A ↔ A.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  simp [IsPositiveDefinite, quadForm]
lemma isMatrixSqrt_cfc {A : Mat d d} (h : A.PosDef) : IsMatrixSqrt A (CFC.sqrt A) :=
  ⟨(posDef_iff _).2 (Matrix.isStrictlyPositive_iff_posDef.1 (IsStrictlyPositive.sqrt A h.isStrictlyPositive)),
    CFC.sqrt_mul_sqrt_self A h.posSemidef.nonneg⟩
lemma eq_cfc_of_isMatrixSqrt {A S : Mat d d} (h : IsMatrixSqrt A S) : S = CFC.sqrt A :=
  (CFC.sqrt_unique h.2 ((posDef_iff _).1 h.1).posSemidef.nonneg).symm
lemma matrixSqrt_eq {A : Mat d d} (h : A.PosDef) : matrixSqrt A = CFC.sqrt A := by
  have hex : ∃ S : Mat d d, IsMatrixSqrt A S := ⟨_, isMatrixSqrt_cfc h⟩
  unfold matrixSqrt
  simp only [dif_pos hex]
  exact eq_cfc_of_isMatrixSqrt (Classical.choose_spec hex)
lemma isUnit_cfc_sqrt {A : Mat d d} (h : A.PosDef) : IsUnit (CFC.sqrt A) :=
  (Matrix.isStrictlyPositive_iff_posDef.1 (IsStrictlyPositive.sqrt A h.isStrictlyPositive)).isUnit
lemma matrixInvSqrt_eq {A : Mat d d} (h : A.PosDef) : matrixInvSqrt A = (CFC.sqrt A)⁻¹ := by
  have hu := isUnit_cfc_sqrt h
  have hud : IsUnit (CFC.sqrt A).det := (Matrix.isUnit_iff_isUnit_det _).1 hu
  have hex : ∃ R : Mat d d, IsMatrixInvSqrt A R :=
    ⟨(CFC.sqrt A)⁻¹, CFC.sqrt A, isMatrixSqrt_cfc h, Matrix.nonsing_inv_mul _ hud,
      Matrix.mul_nonsing_inv _ hud⟩
  unfold matrixInvSqrt
  simp only [dif_pos hex]
  obtain ⟨S, hS, hRS, _⟩ := Classical.choose_spec hex
  rw [eq_cfc_of_isMatrixSqrt hS] at hRS
  exact (Matrix.inv_eq_left_inv hRS).symm
lemma inv_mul_sqrt {A : Mat d d} (h : A.PosDef) : matrixInvSqrt A * matrixSqrt A = 1 := by
  rw [matrixInvSqrt_eq h, matrixSqrt_eq h]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_cfc_sqrt h))
lemma sqrt_mul_inv {A : Mat d d} (h : A.PosDef) : matrixSqrt A * matrixInvSqrt A = 1 := by
  rw [matrixInvSqrt_eq h, matrixSqrt_eq h]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_cfc_sqrt h))
lemma continuous_quadForm : Continuous (fun p : Mat d d × Vec d => quadForm p.1 p.2) := by
  unfold quadForm
  simp only [dotProduct, Matrix.mulVec]
  fun_prop
lemma quadForm_smul (A : Mat d d) (c : ℝ) (x : Vec d) :
    quadForm A (c • x) = c ^ 2 * quadForm A x := by
  simp only [quadForm, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring
/-- Symmetric matrices close to a positive-definite matrix are positive definite. -/
lemma eventually_posDef {H : Mat d d} (hH : IsPositiveDefinite H) :
    ∀ᶠ A in 𝓝[{A : Mat d d | A.IsSymm}] H, IsPositiveDefinite A := by
  have hK : IsCompact (Metric.sphere (0 : Vec d) 1) := isCompact_sphere 0 1
  have hev : ∀ᶠ A in 𝓝 H, ∀ x ∈ Metric.sphere (0 : Vec d) 1, 0 < quadForm A x := by
    refine hK.eventually_forall_of_forall_eventually (fun x hx => ?_)
    have hx0 : x ≠ 0 := by
      intro h; subst h; simp at hx
    exact continuous_quadForm.continuousAt.eventually (lt_mem_nhds (hH.2 x hx0))
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with A hA hsym
  refine ⟨hsym, fun x hx => ?_⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hmem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Vec d) 1 := by
    rw [mem_sphere_iff_norm, sub_zero, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h1 := hA _ hmem
  rw [quadForm_smul] at h1
  have : 0 < (‖x‖⁻¹) ^ 2 := by positivity
  exact pos_of_mul_pos_right h1 this.le
/-- **Continuity of the positive-definite square root and inverse square root.**
At a positive-definite matrix `H`, the maps `matrixSqrt` and `matrixInvSqrt` are
continuous within the symmetric matrices; nearby symmetric matrices are positive
definite and have genuine square roots and inverse square roots. -/
theorem matrixSqrt_continuity (H : Mat d d) (hH : IsPositiveDefinite H) :
    ContinuousWithinAt matrixSqrt {A : Mat d d | A.IsSymm} H ∧
    ContinuousWithinAt matrixInvSqrt {A : Mat d d | A.IsSymm} H ∧
    (∀ᶠ A in 𝓝[{A : Mat d d | A.IsSymm}] H, IsPositiveDefinite A ∧
      IsMatrixSqrt A (matrixSqrt A) ∧
      matrixInvSqrt A * matrixSqrt A = 1 ∧ matrixSqrt A * matrixInvSqrt A = 1) := by
  have hev := eventually_posDef hH
  have hHp : H.PosDef := (posDef_iff _).1 hH
  have hsqrt : ContinuousWithinAt (CFC.sqrt : Mat d d → Mat d d) {A : Mat d d | A.IsSymm} H := by
    have h0 : ContinuousWithinAt (CFC.sqrt : Mat d d → Mat d d) {a : Mat d d | 0 ≤ a} H :=
      continuousOn_cfc_sqrt d H hHp.posSemidef.nonneg
    refine h0.mono_of_mem_nhdsWithin ?_
    filter_upwards [hev] with A hA
    exact ((posDef_iff _).1 hA).posSemidef.nonneg
  refine ⟨?_, ?_, ?_⟩
  · refine hsqrt.congr_of_eventuallyEq ?_ (matrixSqrt_eq hHp)
    filter_upwards [hev] with A hA
    exact matrixSqrt_eq ((posDef_iff _).1 hA)
  · have hinv : ContinuousAt (Inv.inv : Mat d d → Mat d d) (CFC.sqrt H) := by
      apply continuousAt_matrix_inv
      have hdet : (CFC.sqrt H).det ≠ 0 :=
        ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_cfc_sqrt hHp)).ne_zero
      have : (Ring.inverse : ℝ → ℝ) = Inv.inv := by funext x; exact Ring.inverse_eq_inv x
      rw [this]
      exact continuousAt_inv₀ hdet
    refine (hinv.comp_continuousWithinAt hsqrt).congr_of_eventuallyEq ?_ (matrixInvSqrt_eq hHp)
    filter_upwards [hev] with A hA
    exact matrixInvSqrt_eq ((posDef_iff _).1 hA)
  · filter_upwards [hev] with A hA
    have hAp := (posDef_iff _).1 hA
    refine ⟨hA, ?_, inv_mul_sqrt hAp, sqrt_mul_inv hAp⟩
    rw [matrixSqrt_eq hAp]; exact isMatrixSqrt_cfc hAp
end UnstructuredDemand.P7
open Filter Topology Set MeasureTheory Finset
namespace UnstructuredDemand.P7
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
/-- `Y n → x0` in probability: every neighbourhood of `x0` is entered with probability
tending to one. -/
def ConvP (μ : Measure Ω) {X : Type*} [TopologicalSpace X] (Y : ℕ → Ω → X) (x0 : X) : Prop :=
  ∀ U ∈ 𝓝 x0, WithProbabilityOne μ (fun n w => Y n w ∈ U)
lemma ConvP.eventually {X : Type*} [TopologicalSpace X] {Y : ℕ → Ω → X} {x0 : X}
    (h : ConvP μ Y x0) {P : X → Prop} (hP : ∀ᶠ x in 𝓝 x0, P x) :
    WithProbabilityOne μ (fun n w => P (Y n w)) := h _ hP
lemma ConvP.comp {X Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y']
    {Y : ℕ → Ω → X} {x0 : X} (h : ConvP μ Y x0) (f : X → Y') (hf : ContinuousAt f x0) :
    ConvP μ (fun n w => f (Y n w)) (f x0) := fun U hU => h _ (hf.preimage_mem_nhds hU)
lemma ConvP.compWithin {X Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y']
    {Y : ℕ → Ω → X} {x0 : X} (h : ConvP μ Y x0) (s : Set X) (hs : ∀ n w, Y n w ∈ s)
    (f : X → Y') (hf : ContinuousWithinAt f s x0) :
    ConvP μ (fun n w => f (Y n w)) (f x0) := by
  intro U hU
  obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin.1 (hf hU) |> fun ⟨V, hVo, hx0, hsub⟩ =>
    (⟨V, hVo.mem_nhds hx0, hsub⟩ : ∃ V ∈ 𝓝 x0, V ∩ s ⊆ f ⁻¹' U)
  exact wp1_mono (fun n w hw => hVU ⟨hw, hs n w⟩) (h V hV)
lemma ConvP.eventuallyWithin {X : Type*} [TopologicalSpace X] {Y : ℕ → Ω → X} {x0 : X}
    (h : ConvP μ Y x0) (s : Set X) (hs : ∀ n w, Y n w ∈ s) {P : X → Prop}
    (hP : ∀ᶠ x in 𝓝[s] x0, P x) : WithProbabilityOne μ (fun n w => P (Y n w)) := by
  obtain ⟨V, hVo, hx0, hsub⟩ := mem_nhdsWithin.1 hP
  exact wp1_mono (fun n w hw => hsub ⟨hw, hs n w⟩) (h V (hVo.mem_nhds hx0))
lemma ConvP.prod {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    {Y : ℕ → Ω → X} {x0 : X} {Y' : ℕ → Ω → X'} {x0' : X'}
    (h : ConvP μ Y x0) (h' : ConvP μ Y' x0') :
    ConvP μ (fun n w => (Y n w, Y' n w)) (x0, x0') := by
  intro U hU
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 hU
  exact wp1_mono (fun n w hw => hVW ⟨hw.1, hw.2⟩) (wp1_and (h V hV) (h' W hW))
lemma convP_of_norm {E : Type*} [SeminormedAddCommGroup E] {Y : ℕ → Ω → E} {x0 : E}
    (h : ∀ ε > 0, WithProbabilityOne μ (fun n w => ‖Y n w - x0‖ < ε)) : ConvP μ Y x0 := by
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  exact wp1_mono (fun n w hw => hball (by rw [Metric.mem_ball, dist_eq_norm]; exact hw)) (h ε hε)
lemma ConvP.norm_lt {E : Type*} [SeminormedAddCommGroup E] {Y : ℕ → Ω → E} {x0 : E}
    (h : ConvP μ Y x0) (ε : ℝ) (hε : 0 < ε) :
    WithProbabilityOne μ (fun n w => ‖Y n w - x0‖ < ε) := by
  refine wp1_mono (fun n w hw => ?_) (h _ (Metric.ball_mem_nhds x0 hε))
  rwa [Metric.mem_ball, dist_eq_norm] at hw
lemma convP_mat {m k : ℕ} {Y : ℕ → Ω → Mat m k} {x0 : Mat m k}
    (h : ∀ a b, ∀ ε > 0, WithProbabilityOne μ (fun n w => |Y n w a b - x0 a b| < ε)) :
    ConvP μ Y x0 := by
  intro U hU
  have hU' : U ∈ @nhds (Fin m → Fin k → ℝ) _ x0 := hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU'
  have hall := wp1_forall (μ := μ) (fun ab : Fin m × Fin k => fun n w =>
    |Y n w ab.1 ab.2 - x0 ab.1 ab.2| < ε / 2) (fun ab => h ab.1 ab.2 _ (by positivity))
  refine wp1_mono (fun n w hw => hball ?_) hall
  show @dist (Fin m → Fin k → ℝ) _ (Y n w) x0 < ε
  refine (dist_pi_lt_iff hε).2 fun a => (dist_pi_lt_iff hε).2 fun b => ?_
  rw [Real.dist_eq]
  exact lt_of_lt_of_le (hw (a, b)) (by linarith)
lemma ConvP.entries {m k : ℕ} {Y : ℕ → Ω → Mat m k} {x0 : Mat m k} (h : ConvP μ Y x0)
    (ε : ℝ) (hε : 0 < ε) :
    WithProbabilityOne μ (fun n w => ∀ a b, |Y n w a b - x0 a b| < ε) := by
  refine h.eventually (P := fun x : Mat m k => ∀ a b, |x a b - x0 a b| < ε) ?_
  have : ∀ a b, ∀ᶠ x in 𝓝 x0, |(x : Mat m k) a b - x0 a b| < ε := fun a b => by
    have hc : ContinuousAt (fun x : Mat m k => x a b) x0 :=
      ((continuous_apply b).comp (continuous_apply a)).continuousAt
    have := hc.preimage_mem_nhds (Metric.ball_mem_nhds (x0 a b) hε)
    filter_upwards [this] with x hx
    rwa [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hx
  filter_upwards [eventually_all.2 fun a => eventually_all.2 (this a)] with x hx
  exact hx
lemma mulVec_norm_le {m k : ℕ} (B : Mat m k) (c : ℝ) (hc : 0 ≤ c) (hB : ∀ a b, |B a b| ≤ c)
    (x : Vec k) : ‖B.mulVec x‖ ≤ (k * c) * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc ∑ b, |B a b * x b| ≤ ∑ _b : Fin k, c * ‖x‖ := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hB a b) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x b)
          (abs_nonneg _) hc
    _ = k * c * ‖x‖ := by simp; ring
/-- A bound for every entry of a fixed matrix. -/
lemma exists_entry_bound {m k : ℕ} (B : Mat m k) : ∃ c ≥ 0, ∀ a b, |B a b| ≤ c :=
  ⟨∑ a, ∑ b, |B a b|, by positivity, fun a b =>
    le_trans (Finset.single_le_sum (f := fun b => |B a b|) (fun b _ => abs_nonneg _)
      (Finset.mem_univ b))
      (Finset.single_le_sum (f := fun a => ∑ b, |B a b|)
        (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ a))⟩
/-- Entries close to those of a bounded matrix are bounded. -/
lemma entry_bound_of_close {m k : ℕ} (B B0 : Mat m k) (c η : ℝ) (hB0 : ∀ a b, |B0 a b| ≤ c)
    (h : ∀ a b, |B a b - B0 a b| < η) : ∀ a b, |B a b| ≤ c + η := fun a b => by
  have h1 := hB0 a b; have h2 := h a b
  calc |B a b| = |(B a b - B0 a b) + B0 a b| := by ring_nf
    _ ≤ |B a b - B0 a b| + |B0 a b| := abs_add_le _ _
    _ ≤ c + η := by linarith
lemma minSingularValue_spec {m k : ℕ} (A : Mat m k) (x : Vec k) :
    minSingularValue A * ‖x‖ ≤ ‖A.mulVec x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hbdd : BddBelow {r : ℝ | ∃ x : Vec k, ‖x‖ = 1 ∧ r = ‖Matrix.mulVec A x‖} :=
    ⟨0, fun r ⟨_, _, hr⟩ => hr ▸ norm_nonneg _⟩
  have hmem : ‖A.mulVec (‖x‖⁻¹ • x)‖ ∈ {r : ℝ | ∃ x : Vec k, ‖x‖ = 1 ∧ r = ‖Matrix.mulVec A x‖} :=
    ⟨‖x‖⁻¹ • x, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne'], rfl⟩
  have := csInf_le hbdd hmem
  rw [Matrix.mulVec_smul, norm_smul, norm_inv, norm_norm] at this
  unfold minSingularValue
  calc sInf {r : ℝ | ∃ x : Vec k, ‖x‖ = 1 ∧ r = ‖Matrix.mulVec A x‖} * ‖x‖
      ≤ ‖x‖⁻¹ * ‖A.mulVec x‖ * ‖x‖ := mul_le_mul_of_nonneg_right this hxn.le
    _ = ‖A.mulVec x‖ := by field_simp
lemma minSingularValue_pos {m k : ℕ} (A : Mat m k) (hk : 0 < k) (hA : FullColumnRank A) :
    0 < minSingularValue A := by
  have hcomp : IsCompact (Metric.sphere (0 : Vec k) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : Vec k) 1).Nonempty :=
    ⟨Pi.single ⟨0, hk⟩ 1, by rw [mem_sphere_zero_iff_norm, Pi.norm_single, norm_one]⟩
  have hcont : Continuous (fun x : Vec k => ‖A.mulVec x‖) :=
    (continuous_const.matrix_mulVec continuous_id).norm
  obtain ⟨x0, hx0, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  rw [mem_sphere_zero_iff_norm] at hx0
  have hx0ne : x0 ≠ 0 := fun h => by rw [h, norm_zero] at hx0; exact zero_ne_one hx0
  have hpos : 0 < ‖A.mulVec x0‖ := by
    refine norm_pos_iff.2 fun h => hx0ne (hA ?_)
    rw [h, Matrix.mulVec_zero]
  refine lt_of_lt_of_le hpos ?_
  unfold minSingularValue
  refine le_csInf ⟨_, x0, hx0, rfl⟩ fun r ⟨x, hx, hr⟩ => ?_
  rw [hr]
  exact hmin (by rw [mem_sphere_zero_iff_norm]; exact hx)
end UnstructuredDemand.P7
open MeasureTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.P2K
lemma tendsto_zero_of_ofReal {f : ℕ → ℝ≥0∞}
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, f n ≤ ENNReal.ofReal η) : Tendsto f atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  by_cases ht : δ = ⊤
  · exact Eventually.of_forall fun n => by rw [ht]; exact le_top
  · have hp : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' ht
    filter_upwards [h _ hp] with n hn
    rwa [ENNReal.ofReal_toReal ht] at hn
lemma ev_le_of_tendsto {f : ℕ → ℝ≥0∞} (h : Tendsto f atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, f n ≤ ENNReal.ofReal η :=
  (ENNReal.tendsto_nhds_zero.1 h) _ (by simpa using hη)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
/-- Convergence to zero in (outer) probability. -/
def TP (μ : Measure Ω) (Y : ℕ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {w | ε ≤ |Y n w|}) atTop (𝓝 0)
/-- Boundedness in (outer) probability. -/
def BP (μ : Measure Ω) (Y : ℕ → Ω → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, μ {w | K ≤ |Y n w|} ≤ ENNReal.ofReal η
lemma TP.congr {Y Z : ℕ → Ω → ℝ} (h : TP μ Y) (he : ∀ᶠ n in atTop, ∀ w, Y n w = Z n w) :
    TP μ Z := by
  intro ε hε
  refine (h ε hε).congr' ?_
  filter_upwards [he] with n hn
  simp only [hn]
lemma TP.congr_ae {Y Z : ℕ → Ω → ℝ} (h : TP μ Y) (he : ∀ n, Y n =ᵐ[μ] Z n) : TP μ Z := by
  intro ε hε
  refine (h ε hε).congr fun n => measure_congr (Filter.eventuallyEq_set.2 ?_)
  filter_upwards [he n] with w hw
  simp only [Set.mem_setOf_eq, hw]
lemma BP.congr {Y Z : ℕ → Ω → ℝ} (h : BP μ Y) (he : ∀ᶠ n in atTop, ∀ w, Y n w = Z n w) :
    BP μ Z := by
  intro η hη
  obtain ⟨K, hK, hev⟩ := h η hη
  refine ⟨K, hK, ?_⟩
  filter_upwards [hev, he] with n h1 h2
  simpa only [h2] using h1
lemma TP.add {Y Z : ℕ → Ω → ℝ} (hY : TP μ Y) (hZ : TP μ Z) : TP μ (fun n w => Y n w + Z n w) := by
  intro ε hε
  refine tendsto_zero_of_ofReal fun η hη => ?_
  filter_upwards [ev_le_of_tendsto (hY (ε / 2) (by positivity)) (half_pos hη),
    ev_le_of_tendsto (hZ (ε / 2) (by positivity)) (half_pos hη)] with n h1 h2
  have hsub : {w | ε ≤ |Y n w + Z n w|} ⊆ {w | ε / 2 ≤ |Y n w|} ∪ {w | ε / 2 ≤ |Z n w|} := by
    intro w hw
    simp only [Set.mem_setOf_eq, Set.mem_union] at *
    by_contra hc; push Not at hc
    have := abs_add_le (Y n w) (Z n w); linarith
  calc μ {w | ε ≤ |Y n w + Z n w|} ≤ μ {w | ε / 2 ≤ |Y n w|} + μ {w | ε / 2 ≤ |Z n w|} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
lemma TP.neg {Y : ℕ → Ω → ℝ} (hY : TP μ Y) : TP μ (fun n w => -Y n w) := by
  intro ε hε; simpa only [abs_neg] using hY ε hε
lemma TP.sub {Y Z : ℕ → Ω → ℝ} (hY : TP μ Y) (hZ : TP μ Z) : TP μ (fun n w => Y n w - Z n w) := by
  simpa only [sub_eq_add_neg] using hY.add hZ.neg
lemma TP.zero : TP μ (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) := by
  intro ε hε
  simp only [abs_zero]
  have : {w : Ω | ε ≤ 0} = ∅ := by ext w; simp [not_le.2 hε]
  simp [this]
lemma TP.of_le {Y Z : ℕ → Ω → ℝ} (hY : TP μ Y) (h : ∀ᶠ n in atTop, ∀ w, |Z n w| ≤ |Y n w|) :
    TP μ Z := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hY ε hε)
    (Eventually.of_forall fun n => bot_le) ?_
  filter_upwards [h] with n hn
  exact measure_mono fun w hw => le_trans hw (hn w)
lemma TP.sum {ι : Type*} (s : Finset ι) {Y : ι → ℕ → Ω → ℝ} (h : ∀ i ∈ s, TP μ (Y i)) :
    TP μ (fun n w => ∑ i ∈ s, Y i n w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (TP.zero (μ := μ))
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have := h1.add h2
    refine this.congr (Eventually.of_forall fun n w => ?_)
    rw [Finset.sum_insert ha]
lemma TP.bp {Y : ℕ → Ω → ℝ} (hY : TP μ Y) : BP μ Y := fun η hη =>
  ⟨1, one_pos, ev_le_of_tendsto (hY 1 one_pos) hη⟩
lemma BP.mul_TP {Y Z : ℕ → Ω → ℝ} (hY : BP μ Y) (hZ : TP μ Z) :
    TP μ (fun n w => Y n w * Z n w) := by
  intro ε hε
  refine tendsto_zero_of_ofReal fun η hη => ?_
  obtain ⟨K, hK, hev⟩ := hY (η / 2) (half_pos hη)
  filter_upwards [hev, ev_le_of_tendsto (hZ (ε / K) (by positivity)) (half_pos hη)] with n h1 h2
  have hsub : {w | ε ≤ |Y n w * Z n w|} ⊆ {w | K ≤ |Y n w|} ∪ {w | ε / K ≤ |Z n w|} := by
    intro w hw
    simp only [Set.mem_setOf_eq, Set.mem_union] at *
    by_contra hc; push Not at hc
    rw [abs_mul] at hw
    have h3 : |Y n w| * |Z n w| ≤ K * (ε / K) :=
      mul_le_mul hc.1.le hc.2.le (abs_nonneg _) hK.le
    rw [mul_div_cancel₀ _ hK.ne'] at h3
    have h4 : |Y n w| * |Z n w| < K * (ε / K) :=
      mul_lt_mul' hc.1.le hc.2 (abs_nonneg _) hK
    rw [mul_div_cancel₀ _ hK.ne'] at h4
    linarith
  calc μ {w | ε ≤ |Y n w * Z n w|} ≤ μ {w | K ≤ |Y n w|} + μ {w | ε / K ≤ |Z n w|} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
lemma TP.mul_BP {Y Z : ℕ → Ω → ℝ} (hY : TP μ Y) (hZ : BP μ Z) :
    TP μ (fun n w => Y n w * Z n w) := by
  simpa only [mul_comm] using hZ.mul_TP hY
lemma BP.add {Y Z : ℕ → Ω → ℝ} (hY : BP μ Y) (hZ : BP μ Z) : BP μ (fun n w => Y n w + Z n w) := by
  intro η hη
  obtain ⟨K1, hK1, h1⟩ := hY (η / 2) (half_pos hη)
  obtain ⟨K2, hK2, h2⟩ := hZ (η / 2) (half_pos hη)
  refine ⟨K1 + K2, by positivity, ?_⟩
  filter_upwards [h1, h2] with n h1 h2
  have hsub : {w | K1 + K2 ≤ |Y n w + Z n w|} ⊆ {w | K1 ≤ |Y n w|} ∪ {w | K2 ≤ |Z n w|} := by
    intro w hw
    simp only [Set.mem_setOf_eq, Set.mem_union] at *
    by_contra hc; push Not at hc
    have := abs_add_le (Y n w) (Z n w); linarith
  calc μ {w | K1 + K2 ≤ |Y n w + Z n w|} ≤ μ {w | K1 ≤ |Y n w|} + μ {w | K2 ≤ |Z n w|} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
lemma BP.mul {Y Z : ℕ → Ω → ℝ} (hY : BP μ Y) (hZ : BP μ Z) : BP μ (fun n w => Y n w * Z n w) := by
  intro η hη
  obtain ⟨K1, hK1, h1⟩ := hY (η / 2) (half_pos hη)
  obtain ⟨K2, hK2, h2⟩ := hZ (η / 2) (half_pos hη)
  refine ⟨K1 * K2, by positivity, ?_⟩
  filter_upwards [h1, h2] with n h1 h2
  have hsub : {w | K1 * K2 ≤ |Y n w * Z n w|} ⊆ {w | K1 ≤ |Y n w|} ∪ {w | K2 ≤ |Z n w|} := by
    intro w hw
    simp only [Set.mem_setOf_eq, Set.mem_union] at *
    by_contra hc; push Not at hc
    rw [abs_mul] at hw
    have := mul_lt_mul' hc.1.le hc.2 (abs_nonneg _) hK1
    linarith
  calc μ {w | K1 * K2 ≤ |Y n w * Z n w|} ≤ μ {w | K1 ≤ |Y n w|} + μ {w | K2 ≤ |Z n w|} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
/-- A deterministic sequence tending to zero. -/
lemma TP.det {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) : TP μ (fun n _ => a n) := by
  intro ε hε
  have : ∀ᶠ n in atTop, |a n| < ε := by
    have h0 : Tendsto (fun n => |a n|) atTop (𝓝 0) := by simpa using ha.abs
    exact h0.eventually (Iio_mem_nhds hε)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [this] with n hn
  have : {w : Ω | ε ≤ |a n|} = ∅ := by ext w; simp [not_le.2 hn]
  simp [this]
/-- A bounded deterministic sequence. -/
lemma BP.det {a : ℕ → ℝ} {C : ℝ} (ha : ∀ᶠ n in atTop, |a n| ≤ C) : BP μ (fun n _ => a n) := by
  intro η hη
  refine ⟨|C| + 1, by positivity, ?_⟩
  filter_upwards [ha] with n hn
  have : {w : Ω | |C| + 1 ≤ |a n|} = ∅ := by
    ext w; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    linarith [le_abs_self C]
  simp [this]
/-- A single a.e.-measurable random variable is bounded in probability. -/
lemma BP.single [IsFiniteMeasure μ] {Z : Ω → ℝ} (hZ : AEMeasurable Z μ) :
    BP μ (fun _ w => Z w) := by
  intro η hη
  set Z' := hZ.mk Z
  have hZ' : Measurable Z' := hZ.measurable_mk
  have hS : Tendsto (fun K : ℕ => μ {w | (K : ℝ) ≤ |Z' w|}) atTop (𝓝 0) := by
    have hanti : Antitone (fun K : ℕ => {w | (K : ℝ) ≤ |Z' w|}) := by
      intro a b hab w hw
      simp only [Set.mem_setOf_eq] at *
      exact le_trans (by exact_mod_cast hab) hw
    have h1 := tendsto_measure_iInter_atTop (μ := μ)
      (fun K => (measurableSet_le measurable_const hZ'.abs).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    have h2 : (⋂ K : ℕ, {w | (K : ℝ) ≤ |Z' w|}) = ∅ := by
      ext w
      simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall,
        not_le]
      obtain ⟨K, hK⟩ := exists_nat_gt |Z' w|
      exact ⟨K, hK⟩
    rwa [h2, measure_empty] at h1
  obtain ⟨K, hK⟩ := (ev_le_of_tendsto hS hη).exists_forall_of_atTop
  refine ⟨K + 1, by positivity, Eventually.of_forall fun n => ?_⟩
  calc μ {w | (K : ℝ) + 1 ≤ |Z w|} = μ {w | (K : ℝ) + 1 ≤ |Z' w|} := by
        refine measure_congr (Filter.eventuallyEq_set.2 ?_)
        filter_upwards [hZ.ae_eq_mk] with w hw
        simp only [Set.mem_setOf_eq, hw, Z']
    _ ≤ μ {w | ((K + 1 : ℕ) : ℝ) ≤ |Z' w|} := by
        refine measure_mono fun w hw => ?_
        simp only [Set.mem_setOf_eq, Nat.cast_add, Nat.cast_one] at *; exact hw
    _ ≤ ENNReal.ofReal η := hK (K + 1) (by omega)
/-- `TP` of the difference gives convergence in measure. -/
lemma tim_of_TP {X : ℕ → Ω → ℝ} {x : Ω → ℝ} (h : TP μ (fun n w => X n w - x w)) :
    TendstoInMeasure μ X atTop x := by
  intro ε hε
  by_cases ht : ε = ⊤
  · have : ∀ n, {w | ε ≤ edist (X n w) (x w)} = ∅ := fun n => by
      ext w; simp [ht, edist_ne_top]
    simp [this]
  · have hp : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' ht
    refine (h _ hp).congr fun n => ?_
    congr 1; ext w
    simp only [Set.mem_setOf_eq]
    rw [edist_dist, Real.dist_eq, ENNReal.le_ofReal_iff_toReal_le ht (abs_nonneg _)]
end UnstructuredDemand.P2K
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.P2K
open UnstructuredDemand.P7
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
lemma TP_iff_wp1 {Y : ℕ → Ω → ℝ} :
    TP μ Y ↔ ∀ ε : ℝ, 0 < ε → WithProbabilityOne μ (fun n w => |Y n w| < ε) := by
  unfold TP WithProbabilityOne
  simp only [not_lt]
lemma wp1_le_of_wp1 {P : ℕ → Ω → Prop} (hP : WithProbabilityOne μ P) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, μ {w | ¬ P n w} ≤ ENNReal.ofReal η := ev_le_of_tendsto hP hη
/-- Consequences of `γ̂ - γ0 = o_p(n^{-1/4})`. -/
lemma rate_facts {d : ℕ} (γHat : ℕ → Ω → Vec d) (γ0 : Vec d)
    (hγ : StochLittleO μ (fun n w ↦ γHat n w - γ0) (inversePowerRate (1 / 4))) :
    (∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => ‖γHat n w - γ0‖ < δ)) ∧
    TP μ (fun n w => Real.sqrt n * ‖γHat n w - γ0‖ ^ 2) := by
  have hw : ∀ ε : ℝ, 0 < ε → WithProbabilityOne μ (fun n w =>
      ‖(inversePowerRate (1 / 4) n)⁻¹ • (γHat n w - γ0)‖ < ε) := fun ε hε => by
    have := wp1_of_tim _ _ hγ ε hε
    simpa using this
  have hrate : ∀ n : ℕ, 0 < n → (inversePowerRate (1 / 4) n)⁻¹ = (n : ℝ) ^ ((1 : ℝ) / 4) := by
    intro n hn
    unfold inversePowerRate
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [show Real.rpow (n : ℝ) (-(1 / 4)) = (n : ℝ) ^ (-((1 : ℝ) / 4)) from rfl,
      Real.rpow_neg hn'.le, inv_inv]
  have key : ∀ n : ℕ, 0 < n → ∀ w,
      ‖(inversePowerRate (1 / 4) n)⁻¹ • (γHat n w - γ0)‖ = (n : ℝ) ^ ((1 : ℝ) / 4) * ‖γHat n w - γ0‖ := by
    intro n hn w
    rw [norm_smul, hrate n hn, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  constructor
  · intro δ hδ
    refine wp1_eventually ?_ (hw δ hδ)
    filter_upwards [eventually_gt_atTop 0] with n hn w h
    rw [key n hn w] at h
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    nlinarith [norm_nonneg (γHat n w - γ0)]
  · rw [TP_iff_wp1]
    intro ε hε
    refine wp1_eventually ?_ (hw (Real.sqrt ε) (Real.sqrt_pos.2 hε))
    filter_upwards [eventually_gt_atTop 0] with n hn w h
    rw [key n hn w] at h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hsq : Real.sqrt n = ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le, Real.sqrt_eq_rpow]; norm_num
    rw [abs_of_nonneg (by positivity), hsq]
    have h0 : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * ‖γHat n w - γ0‖ := by positivity
    have : ((n : ℝ) ^ ((1 : ℝ) / 4) * ‖γHat n w - γ0‖) ^ 2 < ε := by
      calc _ < Real.sqrt ε ^ 2 := pow_lt_pow_left₀ h h0 (by norm_num)
        _ = ε := Real.sq_sqrt hε.le
    calc ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 * ‖γHat n w - γ0‖ ^ 2
        = ((n : ℝ) ^ ((1 : ℝ) / 4) * ‖γHat n w - γ0‖) ^ 2 := by ring
      _ < ε := this
/-- The local ULLN evaluated at a consistent estimator. -/
theorem ulln_hat [IsProbabilityMeasure μ] {X : Type*} [MeasurableSpace X] {d : ℕ}
    (ξ : ℕ → Ω → X) (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ)
    (N : Set (Vec d)) (hN : IsOpen N) (γ0 : Vec d) (hγ0 : γ0 ∈ N)
    (Φ : Vec d → X → ℝ) (hΦ : ∀ g ∈ N, Measurable (Φ g))
    (D : Ω → ℝ) (hD : Integrable D μ)
    (hcont : ∀ i, ∀ᵐ ω ∂μ, ContinuousOn (fun g => Φ g (ξ i ω)) N)
    (hbound : ∀ᵐ ω ∂μ, ∀ g ∈ N, |Φ g (ξ 0 ω)| ≤ D ω)
    (γHat : ℕ → Ω → Vec d) (hγ : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => ‖γHat n w - γ0‖ < δ)) :
    TP μ (fun n w => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Φ (γHat n w) (ξ i w) -
      ∫ ω, Φ γ0 (ξ 0 ω) ∂μ) := by
  rw [TP_iff_wp1]
  intro ε hε
  obtain ⟨δ, hδ, hU⟩ := local_ulln μ ξ hξ hind hid N hN γ0 hγ0 Φ hΦ D hD hcont hbound (ε / 2)
    (by positivity)
  refine wp1_mono (fun n w h => ?_) (wp1_and hU (hγ δ hδ))
  have := h.1 (γHat n w) h.2
  linarith
end UnstructuredDemand.P2K
open Filter Topology Set
namespace UnstructuredDemand.P2K
variable {d : ℕ}
lemma norm_single_le (l : Fin d) : ‖(Pi.single l 1 : Vec d)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  by_cases h : i = l
  · subst h; simp
  · simp [Pi.single_apply, h]
lemma clm_apply_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (T : Vec d →L[ℝ] F)
    (v : Vec d) : T v = ∑ l, v l • T (Pi.single l 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show (Pi.single l (v l) : Vec d) = v l • (Pi.single l 1 : Vec d) by
    rw [← Pi.single_smul]; simp]
  rw [map_smul]
lemma clm_norm_le_of_entries (T : Vec d →L[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ l, |T (Pi.single l 1)| ≤ C) : ‖T‖ ≤ d * C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [clm_apply_sum T v, Real.norm_eq_abs]
  calc |∑ l, v l • T (Pi.single l 1)| ≤ ∑ l, |v l • T (Pi.single l 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin d, ‖v‖ * C := Finset.sum_le_sum fun l _ => by
        rw [smul_eq_mul, abs_mul]
        have : |v l| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v l
        exact mul_le_mul this (h l) (abs_nonneg _) (norm_nonneg _)
    _ = d * C * ‖v‖ := by simp; ring
/-- Second-order Taylor bound from bounded second partial derivatives. -/
theorem taylor2 (F : Vec d → ℝ) (B : Set (Vec d)) (hB : IsOpen B) (hBc : Convex ℝ B)
    (hF : ∀ g ∈ B, DifferentiableAt ℝ F g)
    (hF2 : ∀ l, ∀ g ∈ B, DifferentiableAt ℝ (fun g => fderiv ℝ F g (Pi.single l 1)) g)
    {L : ℝ} (hL : 0 ≤ L)
    (hH : ∀ g ∈ B, ∀ l m, |fderiv ℝ (fun g => fderiv ℝ F g (Pi.single l 1)) g (Pi.single m 1)| ≤ L)
    {a b : Vec d} (ha : a ∈ B) (hb : b ∈ B) :
    |F b - F a - ∑ l, (b l - a l) * fderiv ℝ F a (Pi.single l 1)| ≤ d * (d * L) * ‖b - a‖ ^ 2 := by
  have h1 : ∀ l, ∀ x ∈ B, |fderiv ℝ F x (Pi.single l 1) - fderiv ℝ F a (Pi.single l 1)| ≤
      d * L * ‖x - a‖ := by
    intro l x hx
    have := hBc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun g => fderiv ℝ F g (Pi.single l 1)) (fun g hg => hF2 l g hg)
      (fun g hg => clm_norm_le_of_entries _ hL fun m => hH g hg l m) ha hx
    simpa [Real.norm_eq_abs] using this
  set G : Vec d → ℝ := fun x => F x - ∑ l, x l * fderiv ℝ F a (Pi.single l 1) with hG
  have hlin : ∀ x, HasFDerivAt (fun x : Vec d => ∑ l, x l * fderiv ℝ F a (Pi.single l 1))
      (∑ l, fderiv ℝ F a (Pi.single l 1) • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin d => ℝ) l) x := by
    intro x
    refine HasFDerivAt.fun_sum fun l _ => ?_
    have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) l).hasFDerivAt
      (x := x)
    have h2 := this.mul_const (fderiv ℝ F a (Pi.single l 1))
    refine h2.congr_fderiv ?_
    ext v; simp [mul_comm]
  have hGd : ∀ x ∈ B, HasFDerivAt G (fderiv ℝ F x - ∑ l, fderiv ℝ F a (Pi.single l 1) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) l) x := fun x hx =>
    (hF x hx).hasFDerivAt.sub (hlin x)
  have hseg : segment ℝ a b ⊆ B := hBc.segment_subset ha hb
  have hbound : ∀ x ∈ segment ℝ a b, ‖fderiv ℝ G x‖ ≤ d * (d * L) * ‖b - a‖ := by
    intro x hx
    rw [(hGd x (hseg hx)).fderiv]
    have hxa : ‖x - a‖ ≤ ‖b - a‖ := by
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
      have : s • a + t • b - a = t • (b - a) := by
        rw [show s = 1 - t by linarith, sub_smul, one_smul, smul_sub]; abel
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
      nlinarith [norm_nonneg (b - a)]
    refine (clm_norm_le_of_entries _ (C := (d : ℝ) * L * ‖b - a‖) (by positivity)
      fun l => ?_).trans (le_of_eq (by ring))
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have e : ∑ k, fderiv ℝ F a (Pi.single k 1) * (Pi.single l (1 : ℝ) : Vec d) k =
        fderiv ℝ F a (Pi.single l 1) := by
      rw [Finset.sum_eq_single l]
      · simp
      · intro k _ hk; simp [Pi.single_apply, hk]
      · simp
    rw [e]
    calc _ ≤ d * L * ‖x - a‖ := h1 l x (hseg hx)
      _ ≤ d * L * ‖b - a‖ := by gcongr
  have hmvt := (convex_segment a b).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := G)
    (fun x hx => (hGd x (hseg hx)).differentiableAt) hbound (left_mem_segment ℝ a b)
    (right_mem_segment ℝ a b)
  have hval : G b - G a = F b - F a - ∑ l, (b l - a l) * fderiv ℝ F a (Pi.single l 1) := by
    simp only [hG, sub_mul, Finset.sum_sub_distrib]; ring
  rw [← hval, ← Real.norm_eq_abs]
  calc ‖G b - G a‖ ≤ d * (d * L) * ‖b - a‖ * ‖b - a‖ := hmvt
    _ = d * (d * L) * ‖b - a‖ ^ 2 := by ring
end UnstructuredDemand.P2K
open Filter Topology Set
namespace UnstructuredDemand.P2K
open UnstructuredDemand.P7
variable {d q : ℕ}
lemma fderiv_comp_apply' (F : Vec d → Vec q) (g : Vec d) (hd : DifferentiableAt ℝ F g) (a : Fin q)
    (v : Vec d) : fderiv ℝ (fun g => F g a) g v = fderiv ℝ F g v a := by
  have h : HasFDerivAt (fun g => F g a)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) a).comp (fderiv ℝ F g)) g :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) a).hasFDerivAt.comp g hd.hasFDerivAt
  rw [h.fderiv]; rfl
/-- Second partials of a component of a `C²` vector map. -/
lemma second_partial (F : Vec d → Vec q) (N : Set (Vec d)) (hN : IsOpen N)
    (hF : ContDiffOn ℝ 2 F N) (g : Vec d) (hg : g ∈ N) (a : Fin q) (l m : Fin d) :
    DifferentiableAt ℝ (fun g => fderiv ℝ (fun g => F g a) g (Pi.single l 1)) g ∧
    fderiv ℝ (fun g => fderiv ℝ (fun g => F g a) g (Pi.single l 1)) g (Pi.single m 1) =
      fderiv ℝ (fderiv ℝ F) g (Pi.single m 1) (Pi.single l 1) a := by
  have hdF : ∀ g ∈ N, DifferentiableAt ℝ F g := fun g hg =>
    (hF.contDiffAt (hN.mem_nhds hg)).differentiableAt (by norm_num)
  have hF1 : ContDiffOn ℝ 1 (fderiv ℝ F) N := hF.fderiv_of_isOpen hN (by norm_num)
  have hdd : DifferentiableAt ℝ (fderiv ℝ F) g :=
    (hF1.contDiffAt (hN.mem_nhds hg)).differentiableAt (by norm_num)
  set Λ : (Vec d →L[ℝ] Vec q) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) a).comp
      (ContinuousLinearMap.apply ℝ (Vec q) (Pi.single l (1 : ℝ) : Vec d))
  have heq : (fun g => fderiv ℝ (fun g => F g a) g (Pi.single l 1)) =ᶠ[𝓝 g]
      fun g => Λ (fderiv ℝ F g) := by
    filter_upwards [hN.mem_nhds hg] with g' hg'
    rw [fderiv_comp_apply' F g' (hdF g' hg')]; rfl
  have hΛ : HasFDerivAt (fun g => Λ (fderiv ℝ F g)) (Λ.comp (fderiv ℝ (fderiv ℝ F) g)) g :=
    Λ.hasFDerivAt.comp g hdd.hasFDerivAt
  have hh := hΛ.congr_of_eventuallyEq heq
  refine ⟨hh.differentiableAt, ?_⟩
  rw [hh.fderiv]; rfl
lemma abs_second_le (F : Vec d → Vec q) (N : Set (Vec d)) (hN : IsOpen N)
    (hF : ContDiffOn ℝ 2 F N) (g : Vec d) (hg : g ∈ N) (a : Fin q) (l m : Fin d) :
    |fderiv ℝ (fun g => fderiv ℝ (fun g => F g a) g (Pi.single l 1)) g (Pi.single m 1)| ≤
      ‖fderiv ℝ (fderiv ℝ F) g‖ := by
  rw [(second_partial F N hN hF g hg a l m).2, ← Real.norm_eq_abs]
  refine (norm_le_pi_norm _ a).trans ?_
  refine ((fderiv ℝ (fderiv ℝ F) g (Pi.single m 1)).le_opNorm _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (norm_single_le l)).trans ?_
  refine ((fderiv ℝ (fderiv ℝ F) g).le_opNorm _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_single_le m)
lemma abs_first_le (F : Vec d → Vec q) (g : Vec d) (hd : DifferentiableAt ℝ F g) (a : Fin q)
    (l : Fin d) : |fderiv ℝ (fun g => F g a) g (Pi.single l 1)| ≤ ‖fderiv ℝ F g‖ := by
  rw [fderiv_comp_apply' F g hd, ← Real.norm_eq_abs]
  refine (norm_le_pi_norm _ a).trans ?_
  refine ((fderiv ℝ F g).le_opNorm _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_single_le l)
lemma contOn_first (F : Vec d → Vec q) (N : Set (Vec d)) (hN : IsOpen N)
    (hF : ContDiffOn ℝ 2 F N) (a : Fin q) (l : Fin d) :
    ContinuousOn (fun g => fderiv ℝ (fun g => F g a) g (Pi.single l 1)) N := by
  have hc : ContinuousOn (fderiv ℝ F) N := hF.continuousOn_fderiv_of_isOpen hN (by norm_num)
  have hdF : ∀ g ∈ N, DifferentiableAt ℝ F g := fun g hg =>
    (hF.contDiffAt (hN.mem_nhds hg)).differentiableAt (by norm_num)
  have h2 : ContinuousOn (fun g => fderiv ℝ F g (Pi.single l 1) a) N :=
    (continuous_apply a).comp_continuousOn
      ((ContinuousLinearMap.apply ℝ (Vec q) (Pi.single l (1 : ℝ) : Vec d)).continuous.comp_continuousOn hc)
  exact h2.congr fun g hg => fderiv_comp_apply' F g (hdF g hg) a _
lemma contOn_second (F : Vec d → Vec q) (N : Set (Vec d)) (hN : IsOpen N)
    (hF : ContDiffOn ℝ 2 F N) (a : Fin q) (l m : Fin d) :
    ContinuousOn (fun g => fderiv ℝ (fun g => fderiv ℝ (fun g => F g a) g (Pi.single l 1)) g
      (Pi.single m 1)) N := by
  have hF1 : ContDiffOn ℝ 1 (fderiv ℝ F) N := hF.fderiv_of_isOpen hN (by norm_num)
  have hc : ContinuousOn (fderiv ℝ (fderiv ℝ F)) N := hF1.continuousOn_fderiv_of_isOpen hN le_rfl
  have h2 : ContinuousOn (fun g => fderiv ℝ (fderiv ℝ F) g (Pi.single m 1) (Pi.single l 1) a) N :=
    (continuous_apply a).comp_continuousOn
      ((ContinuousLinearMap.apply ℝ (Vec q) (Pi.single l (1 : ℝ) : Vec d)).continuous.comp_continuousOn
        ((ContinuousLinearMap.apply ℝ (Vec d →L[ℝ] Vec q) (Pi.single m (1 : ℝ) : Vec d)).continuous.comp_continuousOn hc))
  exact h2.congr fun g hg => (second_partial F N hN hF g hg a l m).2
/-- The difference-quotient surrogates agree with the true partials on `N`. -/
lemma dq_first {X : Type*} [MeasurableSpace X] (N : Set (Vec d)) (hN : IsOpen N)
    (f : Vec d → X → Vec q) (x : X) (hF : ContDiffOn ℝ 2 (fun g => f g x) N) (a : Fin q)
    (g : Vec d) (hg : g ∈ N) (l : Fin d) :
    dq N (fun g x => f g x a) g l x = fderiv ℝ (fun g => f g x a) g (Pi.single l 1) := by
  refine dq_eq N hN (fun g x => f g x a) g hg l x ?_
  have hd := (hF.contDiffAt (hN.mem_nhds hg)).differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  exact differentiableAt_pi.1 hd a
lemma dq_second {X : Type*} [MeasurableSpace X] (N : Set (Vec d)) (hN : IsOpen N)
    (f : Vec d → X → Vec q) (x : X) (hF : ContDiffOn ℝ 2 (fun g => f g x) N) (a : Fin q)
    (g : Vec d) (hg : g ∈ N) (l m : Fin d) :
    dq N (fun g' x => dq N (fun g x => f g x a) g' l x) g m x =
      fderiv ℝ (fun g => fderiv ℝ (fun g => f g x a) g (Pi.single l 1)) g (Pi.single m 1) := by
  have heq : (fun g' => dq N (fun g x => f g x a) g' l x) =ᶠ[𝓝 g]
      fun g' => fderiv ℝ (fun g => f g x a) g' (Pi.single l 1) := by
    filter_upwards [hN.mem_nhds hg] with g' hg'
    exact dq_first N hN f x hF a g' hg' l
  have hd := (second_partial (fun g => f g x) N hN hF g hg a l m).1
  rw [dq_eq N hN _ g hg m x (hd.congr_of_eventuallyEq heq), heq.fderiv_eq]
end UnstructuredDemand.P2K
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.P2K
open UnstructuredDemand.P7
variable {Ω X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω} {d q : ℕ}
/-- An i.i.d. family of `C²` vector functions with a square-integrable envelope. -/
structure IIDFam (μ : Measure Ω) (ξ : ℕ → Ω → X) (N : Set (Vec d)) (γ0 : Vec d)
    (f : Vec d → X → Vec q) (D : ℕ → Ω → ℝ) : Prop where
  hξ : ∀ i, Measurable (ξ i)
  hind : iIndepFun ξ μ
  hid : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ
  hN : IsOpen N
  hγ0 : γ0 ∈ N
  hf : ∀ g ∈ N, Measurable (f g)
  good : ∀ i, ∀ᵐ ω ∂μ, ContDiffOn ℝ 2 (fun g => f g (ξ i ω)) N ∧ ∀ g ∈ N,
    ‖f g (ξ i ω)‖ ≤ D i ω ∧ ‖fderiv ℝ (fun g => f g (ξ i ω)) g‖ ≤ D i ω ∧
      ‖fderiv ℝ (fderiv ℝ (fun g => f g (ξ i ω))) g‖ ≤ D i ω
  hD : MemLp (D 0) 2 μ
namespace IIDFam
variable {ξ : ℕ → Ω → X} {N : Set (Vec d)} {γ0 : Vec d} {f : Vec d → X → Vec q} {D : ℕ → Ω → ℝ}
lemma goodAll (P : IIDFam μ ξ N γ0 f D) : ∀ᵐ ω ∂μ, ∀ i, ContDiffOn ℝ 2 (fun g => f g (ξ i ω)) N ∧
    ∀ g ∈ N, ‖f g (ξ i ω)‖ ≤ D i ω ∧ ‖fderiv ℝ (fun g => f g (ξ i ω)) g‖ ≤ D i ω ∧
      ‖fderiv ℝ (fderiv ℝ (fun g => f g (ξ i ω))) g‖ ≤ D i ω :=
  ae_all_iff.2 P.good
lemma hDint [IsProbabilityMeasure μ] (P : IIDFam μ ξ N γ0 f D) : Integrable (D 0) μ :=
  P.hD.integrable one_le_two
lemma meas_comp (P : IIDFam μ ξ N γ0 f D) (a : Fin q) (g : Vec d) (hg : g ∈ N) :
    Measurable (fun x => f g x a) := (measurable_pi_apply a).comp (P.hf g hg)
/-- ULLN for the value of a component, at `γ̂`. -/
theorem value [IsProbabilityMeasure μ] (P : IIDFam μ ξ N γ0 f D) (a : Fin q)
    (γHat : ℕ → Ω → Vec d)
    (hγ : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => ‖γHat n w - γ0‖ < δ)) :
    TP μ (fun n w => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (γHat n w) (ξ i w) a -
      ∫ ω, f γ0 (ξ 0 ω) a ∂μ) := by
  refine ulln_hat ξ P.hξ P.hind P.hid N P.hN γ0 P.hγ0 (fun g x => f g x a)
    (fun g hg => P.meas_comp a g hg) (D 0) P.hDint (fun i => ?_) ?_ γHat hγ
  · filter_upwards [P.good i] with ω hω
    exact (continuous_apply a).comp_continuousOn hω.1.continuousOn
  · filter_upwards [P.good 0] with ω hω g hg
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ a).trans (hω.2 g hg).1
/-- ULLN for the difference-quotient surrogate of a first partial, at `γ̂`. -/
theorem partial_dq [IsProbabilityMeasure μ] (P : IIDFam μ ξ N γ0 f D) (a : Fin q) (l : Fin d)
    (γHat : ℕ → Ω → Vec d)
    (hγ : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => ‖γHat n w - γ0‖ < δ)) :
    TP μ (fun n w => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, dq N (fun g x => f g x a) (γHat n w) l (ξ i w) -
      ∫ ω, dq N (fun g x => f g x a) γ0 l (ξ 0 ω) ∂μ) := by
  refine ulln_hat ξ P.hξ P.hind P.hid N P.hN γ0 P.hγ0 (fun g x => dq N (fun g x => f g x a) g l x)
    (fun g hg => measurable_dq N _ (fun g' hg' => P.meas_comp a g' hg') g hg l) (D 0) P.hDint
    (fun i => ?_) ?_ γHat hγ
  · filter_upwards [P.good i] with ω hω
    exact (contOn_first (fun g => f g (ξ i ω)) N P.hN hω.1 a l).congr fun g hg =>
      dq_first N P.hN f (ξ i ω) hω.1 a g hg l
  · filter_upwards [P.good 0] with ω hω g hg
    rw [dq_first N P.hN f (ξ 0 ω) hω.1 a g hg l]
    have hd := (hω.1.contDiffAt (P.hN.mem_nhds hg)).differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
    exact (abs_first_le (fun g => f g (ξ 0 ω)) g hd a l).trans (hω.2 g hg).2.1
/-- ULLN for products of components of two families, at `γ̂`. -/
theorem prod_value [IsProbabilityMeasure μ] {q' : ℕ} {f' : Vec d → X → Vec q'} {D' : ℕ → Ω → ℝ}
    (P : IIDFam μ ξ N γ0 f D) (P' : IIDFam μ ξ N γ0 f' D') (a : Fin q) (b : Fin q')
    (γHat : ℕ → Ω → Vec d)
    (hγ : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => ‖γHat n w - γ0‖ < δ)) :
    TP μ (fun n w => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (γHat n w) (ξ i w) a * f' (γHat n w) (ξ i w) b -
      ∫ ω, f γ0 (ξ 0 ω) a * f' γ0 (ξ 0 ω) b ∂μ) := by
  refine ulln_hat ξ P.hξ P.hind P.hid N P.hN γ0 P.hγ0 (fun g x => f g x a * f' g x b)
    (fun g hg => (P.meas_comp a g hg).mul (P'.meas_comp b g hg)) (fun ω => D 0 ω * D' 0 ω)
    (P.hD.integrable_mul P'.hD) (fun i => ?_) ?_ γHat hγ
  · filter_upwards [P.good i, P'.good i] with ω hω hω'
    exact ((continuous_apply a).comp_continuousOn hω.1.continuousOn).mul
      ((continuous_apply b).comp_continuousOn hω'.1.continuousOn)
  · filter_upwards [P.good 0, P'.good 0] with ω hω hω' g hg
    rw [abs_mul]
    have h1 : |f g (ξ 0 ω) a| ≤ D 0 ω := by
      rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ a).trans (hω.2 g hg).1
    have h2 : |f' g (ξ 0 ω) b| ≤ D' 0 ω := by
      rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ b).trans (hω'.2 g hg).1
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
/-- `√n`-tightness of a centred component average at `γ0`. -/
theorem tight [IsProbabilityMeasure μ] (P : IIDFam μ ξ N γ0 f D) (a : Fin q)
    (h0 : ∫ ω, f γ0 (ξ 0 ω) a ∂μ = 0) :
    BP μ (fun n w => Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f γ0 (ξ i w) a)) := by
  set Y : ℕ → Ω → ℝ := fun i w => f γ0 (ξ i w) a with hYdef
  have hm : Measurable (fun x => f γ0 x a) := P.meas_comp a γ0 P.hγ0
  have hY0 : MemLp (Y 0) 2 μ := by
    refine P.hD.of_le (hm.comp (P.hξ 0)).aestronglyMeasurable ?_
    filter_upwards [P.good 0] with ω hω
    have h1 := (hω.2 γ0 P.hγ0).1
    calc ‖Y 0 ω‖ ≤ ‖f γ0 (ξ 0 ω)‖ := norm_le_pi_norm _ a
      _ ≤ D 0 ω := h1
      _ ≤ ‖D 0 ω‖ := le_abs_self _
  have hY2 : ∀ i, MemLp (Y i) 2 μ := fun i => ((P.hid i).comp hm).memLp_iff.2 hY0
  have hYm : ∀ i, ∫ w, Y i w ∂μ = 0 := fun i => by
    rw [← h0]; exact ((P.hid i).comp hm).integral_eq
  have hindY : ∀ i k, i ≠ k → IndepFun (Y i) (Y k) μ := fun i k hik =>
    (P.hind.comp (fun _ x => f γ0 x a) (fun _ => hm)).indepFun hik
  set v : ℝ := Var[Y 0; μ] with hv
  set S : ℕ → Ω → ℝ := fun n w => ∑ i ∈ Finset.range n, Y i w with hS
  have hS2 : ∀ n, MemLp (S n) 2 μ := fun n => by
    have := memLp_finsetSum' (Finset.range n) (fun i _ => hY2 i)
    convert this using 1
    ext w; simp [hS]
  have hSmean : ∀ n, ∫ w, S n w ∂μ = 0 := fun n => by
    simp only [hS]
    rw [integral_finsetSum _ (fun i _ => (hY2 i).integrable one_le_two)]
    simp [hYm]
  have hSvar : ∀ n, Var[S n; μ] = n * v := fun n => by
    have h1 : Var[∑ i ∈ Finset.range n, Y i; μ] = ∑ i ∈ Finset.range n, Var[Y i; μ] :=
      IndepFun.variance_sum (fun i _ => hY2 i) (fun i _ k _ hik => hindY i k hik)
    have h2 : S n = ∑ i ∈ Finset.range n, Y i := by ext w; simp [hS]
    rw [h2, h1]
    have h3 : ∀ i ∈ Finset.range n, Var[Y i; μ] = v := fun i _ =>
      ((P.hid i).comp hm).variance_eq
    rw [Finset.sum_congr rfl h3]
    simp
  have hv0 : 0 ≤ v := variance_nonneg _ _
  intro η hη
  refine ⟨Real.sqrt (v / η) + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  set K := Real.sqrt (v / η) + 1
  have hK : 0 < K := by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hcheb := meas_ge_le_variance_div_sq (hS2 n) (c := K * Real.sqrt n) (by positivity)
  rw [hSvar n, hSmean n] at hcheb
  have hval : (n : ℝ) * v / (K * Real.sqrt n) ^ 2 = v / K ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hn'.le]; field_simp
  rw [hval] at hcheb
  refine le_trans (measure_mono fun w hw => ?_) (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
  · simp only [Set.mem_setOf_eq] at hw ⊢
    rw [sub_zero]
    have he : Real.sqrt n * ((n : ℝ)⁻¹ * S n w) = S n w / Real.sqrt n := by
      rw [eq_div_iff hsq.ne']
      calc Real.sqrt n * ((n : ℝ)⁻¹ * S n w) * Real.sqrt n
          = (Real.sqrt n * Real.sqrt n) * (n : ℝ)⁻¹ * S n w := by ring
        _ = S n w := by rw [Real.mul_self_sqrt hn'.le, mul_inv_cancel₀ hn'.ne', one_mul]
    have hw' : K ≤ |Real.sqrt n * ((n : ℝ)⁻¹ * S n w)| := hw
    rw [he, abs_div, abs_of_pos hsq, le_div_iff₀ hsq] at hw'
    exact hw'
  · rw [div_le_iff₀ (by positivity)]
    have h1 : v / η ≤ K ^ 2 := by
      have := Real.sq_sqrt (show 0 ≤ v / η by positivity)
      nlinarith [Real.sqrt_nonneg (v / η)]
    rw [div_le_iff₀ hη] at h1
    linarith
end IIDFam
end UnstructuredDemand.P2K
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.P2K
open UnstructuredDemand.P7
lemma exists_pos_le_finite {ι : Type*} [Fintype ι] (δ : ι → ℝ) (hδ : ∀ i, 0 < δ i) :
    ∃ δ0 > 0, ∀ i, δ0 ≤ δ i := by
  classical
  by_cases h : (Finset.univ : Finset ι).Nonempty
  · refine ⟨Finset.univ.inf' h δ, (Finset.lt_inf'_iff h).2 fun i _ => hδ i, fun i =>
      Finset.inf'_le _ (Finset.mem_univ i)⟩
  · refine ⟨1, one_pos, fun i => absurd ⟨i, Finset.mem_univ i⟩ h⟩
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
lemma TP.of_le_wp1 {Y Z : ℕ → Ω → ℝ} (hY : TP μ Y) {C : ℝ} (hC : 0 ≤ C)
    (h : WithProbabilityOne μ (fun n w => |Z n w| ≤ C * |Y n w|)) : TP μ Z := by
  rw [TP_iff_wp1] at hY ⊢
  intro ε hε
  refine wp1_mono (fun n w hw => ?_) (wp1_and h (hY (ε / (C + 1)) (by positivity)))
  have h2 : C * |Y n w| ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hw.2.le hC
  have h3 : C * (ε / (C + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  linarith [hw.1]
variable {X : Type*} [MeasurableSpace X] {d q : ℕ}
lemma mean_hasFDerivAt (n : ℕ) (φ : ℕ → Vec d → ℝ) (g : Vec d)
    (hd : ∀ i, DifferentiableAt ℝ (φ i) g) :
    HasFDerivAt (fun g => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, φ i g)
      ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fderiv ℝ (φ i) g) g := by
  have h := HasFDerivAt.fun_sum (u := Finset.range n) (A := φ) (x := g)
    (fun i _ => (hd i).hasFDerivAt)
  exact h.const_mul _
lemma mean_fderiv_apply (n : ℕ) (φ : ℕ → Vec d → ℝ) (g : Vec d)
    (hd : ∀ i, DifferentiableAt ℝ (φ i) g) (v : Vec d) :
    fderiv ℝ (fun g => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, φ i g) g v =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, fderiv ℝ (φ i) g v := by
  rw [(mean_hasFDerivAt n φ g hd).fderiv]
  simp [ContinuousLinearMap.sum_apply]
namespace IIDFam
variable {ξ : ℕ → Ω → X} {N : Set (Vec d)} {γ0 : Vec d} {f : Vec d → X → Vec q} {D : ℕ → Ω → ℝ}
/-- Second-order Taylor remainder of the sample mean, at `γ̂`, scaled by `√n`. -/
theorem taylor [IsProbabilityMeasure μ] (P : IIDFam μ ξ N γ0 f D) (a : Fin q)
    (γHat : ℕ → Ω → Vec d)
    (hγ : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => ‖γHat n w - γ0‖ < δ))
    (hγ2 : TP μ (fun n w => Real.sqrt n * ‖γHat n w - γ0‖ ^ 2)) :
    TP μ (fun n w => Real.sqrt n *
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (γHat n w) (ξ i w) a -
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f γ0 (ξ i w) a -
        ∑ l, (γHat n w - γ0) l * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          fderiv ℝ (fun g => f g (ξ i w) a) (γHat n w) (Pi.single l 1)))) := by
  set Φ : Fin d × Fin d → Vec d → X → ℝ := fun p g x =>
    dq N (fun g' x => dq N (fun g x => f g x a) g' p.1 x) g p.2 x with hΦ
  have hΦm : ∀ p, ∀ g ∈ N, Measurable (Φ p g) := fun p g hg =>
    measurable_dq N _ (fun g' hg' => measurable_dq N _ (fun g'' hg'' => P.meas_comp a g'' hg'') g' hg'
      p.1) g hg p.2
  have hU : ∀ p, ∃ δ > 0, WithProbabilityOne μ (fun n w => ∀ g, ‖g - γ0‖ < δ →
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Φ p g (ξ i w) - ∫ ω, Φ p γ0 (ξ 0 ω) ∂μ| ≤ 1) := by
    intro p
    refine local_ulln μ ξ P.hξ P.hind P.hid N P.hN γ0 P.hγ0 (Φ p) (hΦm p) (D 0) P.hDint
      (fun i => ?_) ?_ 1 one_pos
    · filter_upwards [P.good i] with ω hω
      exact (contOn_second (fun g => f g (ξ i ω)) N P.hN hω.1 a p.1 p.2).congr fun g hg =>
        dq_second N P.hN f (ξ i ω) hω.1 a g hg p.1 p.2
    · filter_upwards [P.good 0] with ω hω g hg
      rw [hΦ]; simp only
      rw [dq_second N P.hN f (ξ 0 ω) hω.1 a g hg p.1 p.2]
      exact (abs_second_le (fun g => f g (ξ 0 ω)) N P.hN hω.1 g hg a p.1 p.2).trans (hω.2 g hg).2.2
  choose δf hδf hUf using hU
  obtain ⟨r, hr, hrN⟩ := Metric.isOpen_iff.1 P.hN γ0 P.hγ0
  obtain ⟨δ1, hδ1, hδ1le⟩ := exists_pos_le_finite δf hδf
  set δ := min δ1 r
  have hδ : 0 < δ := lt_min hδ1 hr
  set L : ℝ := ∑ p : Fin d × Fin d, (|∫ ω, Φ p γ0 (ξ 0 ω) ∂μ| + 1)
  have hL : 0 ≤ L := Finset.sum_nonneg fun p _ => by positivity
  have hLp : ∀ p, |∫ ω, Φ p γ0 (ξ 0 ω) ∂μ| + 1 ≤ L := fun p =>
    Finset.single_le_sum (f := fun p : Fin d × Fin d => |∫ ω, Φ p γ0 (ξ 0 ω) ∂μ| + 1)
      (fun p _ => by positivity) (Finset.mem_univ p)
  refine hγ2.of_le_wp1 (C := d * (d * L)) (by positivity) ?_
  have hev := wp1_and (wp1_and (wp1_forall _ hUf) (hγ δ hδ)) (wp1_ae P.goodAll)
  refine wp1_mono (fun n w hw => ?_) hev
  obtain ⟨⟨hH, hγn⟩, hg⟩ := hw
  set B := Metric.ball γ0 δ
  have hBN : B ⊆ N := fun g hg => hrN (Metric.ball_subset_ball (min_le_right _ _) hg)
  have hdiff : ∀ i, ∀ g ∈ B, DifferentiableAt ℝ (fun g => f g (ξ i w) a) g := fun i g hgB =>
    differentiableAt_pi.1 (((hg i).1.contDiffAt (P.hN.mem_nhds (hBN hgB))).differentiableAt
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0)) a
  set F : Vec d → ℝ := fun g => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f g (ξ i w) a with hFdef
  have hFd : ∀ g ∈ B, DifferentiableAt ℝ F g := fun g hgB =>
    (mean_hasFDerivAt n (fun i g => f g (ξ i w) a) g fun i => hdiff i g hgB).differentiableAt
  have hFl : ∀ l, ∀ g ∈ B, (fun g => fderiv ℝ F g (Pi.single l 1)) =ᶠ[𝓝 g]
      fun g => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        fderiv ℝ (fun g => f g (ξ i w) a) g (Pi.single l 1) := by
    intro l g hgB
    filter_upwards [Metric.isOpen_ball.mem_nhds hgB] with g' hg'
    exact mean_fderiv_apply n (fun i g => f g (ξ i w) a) g' (fun i => hdiff i g' hg') _
  have hd2 : ∀ i l, ∀ g ∈ B, DifferentiableAt ℝ
      (fun g => fderiv ℝ (fun g => f g (ξ i w) a) g (Pi.single l 1)) g := fun i l g hgB =>
    (second_partial (fun g => f g (ξ i w)) N P.hN (hg i).1 g (hBN hgB) a l l).1
  have hF2 : ∀ l, ∀ g ∈ B, DifferentiableAt ℝ (fun g => fderiv ℝ F g (Pi.single l 1)) g :=
    fun l g hgB => ((mean_hasFDerivAt n _ g fun i => hd2 i l g hgB).differentiableAt).congr_of_eventuallyEq
      (hFl l g hgB)
  have hHB : ∀ g ∈ B, ∀ l m,
      |fderiv ℝ (fun g => fderiv ℝ F g (Pi.single l 1)) g (Pi.single m 1)| ≤ L := by
    intro g hgB l m
    rw [(hFl l g hgB).fderiv_eq, mean_fderiv_apply n _ g (fun i => hd2 i l g hgB)]
    have hgδ : ‖g - γ0‖ < δf (l, m) := by
      have : dist g γ0 < δ := hgB
      rw [dist_eq_norm] at this
      exact lt_of_lt_of_le this ((min_le_left _ _).trans (hδ1le (l, m)))
    have h1 := hH (l, m) g hgδ
    have e : ∀ i, Φ (l, m) g (ξ i w) =
        fderiv ℝ (fun g => fderiv ℝ (fun g => f g (ξ i w) a) g (Pi.single l 1)) g (Pi.single m 1) :=
      fun i => dq_second N P.hN f (ξ i w) (hg i).1 a g (hBN hgB) l m
    simp only [e] at h1
    have := abs_sub_abs_le_abs_sub ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      fderiv ℝ (fun g => fderiv ℝ (fun g => f g (ξ i w) a) g (Pi.single l 1)) g (Pi.single m 1))
      (∫ ω, Φ (l, m) γ0 (ξ 0 ω) ∂μ)
    linarith [hLp (l, m)]
  have hγB : γHat n w ∈ B := by
    show dist (γHat n w) γ0 < δ; rw [dist_eq_norm]; exact hγn
  have hT := taylor2 F B Metric.isOpen_ball (convex_ball γ0 δ) hFd hF2 hL hHB hγB
    (Metric.mem_ball_self hδ)
  have hFl' : ∀ l, fderiv ℝ F (γHat n w) (Pi.single l 1) = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      fderiv ℝ (fun g => f g (ξ i w) a) (γHat n w) (Pi.single l 1) := fun l =>
    (hFl l _ hγB).eq_of_nhds
  simp only [hFl'] at hT
  have hnorm : ‖γ0 - γHat n w‖ = ‖γHat n w - γ0‖ := norm_sub_rev _ _
  rw [hnorm] at hT
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (show 0 ≤ Real.sqrt n * ‖γHat n w - γ0‖ ^ 2 by positivity)]
  have hrw : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (γHat n w) (ξ i w) a -
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f γ0 (ξ i w) a -
        ∑ l, (γHat n w - γ0) l * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          fderiv ℝ (fun g => f g (ξ i w) a) (γHat n w) (Pi.single l 1))| =
      |F γ0 - F (γHat n w) - ∑ l, (γ0 l - γHat n w l) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          fderiv ℝ (fun g => f g (ξ i w) a) (γHat n w) (Pi.single l 1))| := by
    rw [← abs_neg]; congr 1
    simp only [hFdef, Pi.sub_apply, neg_sub, sub_mul, Finset.sum_sub_distrib]; ring
  rw [hrw]
  calc Real.sqrt n * |F γ0 - F (γHat n w) - _| ≤ Real.sqrt n * (d * (d * L) * ‖γHat n w - γ0‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hT (Real.sqrt_nonneg _)
    _ = d * (d * L) * (Real.sqrt n * ‖γHat n w - γ0‖ ^ 2) := by ring
end IIDFam
end UnstructuredDemand.P2K
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Uniformity
namespace UnstructuredDemand.P2K
open UnstructuredDemand.P7
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
/-- Continuous mapping for convergence in probability toward a random limit, via compact
sets carrying most of the limit's mass. -/
theorem cmt {Z Z' : Type*} [PseudoMetricSpace Z] [PseudoMetricSpace Z'] (Ψ : Z → Z')
    (Yn : ℕ → Ω → Z) (Y : Ω → Z)
    (hY : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => dist (Yn n w) (Y w) < δ))
    (hK : ∀ η : ℝ, 0 < η → ∃ K : Set Z, IsCompact K ∧ (∀ z ∈ K, ContinuousAt Ψ z) ∧
      μ {w | Y w ∉ K} ≤ ENNReal.ofReal η) :
    ∀ ε : ℝ, 0 < ε → WithProbabilityOne μ (fun n w => dist (Ψ (Yn n w)) (Ψ (Y w)) < ε) := by
  intro ε hε
  refine tendsto_zero_of_ofReal fun η hη => ?_
  obtain ⟨K, hKc, hKcont, hKm⟩ := hK (η / 2) (half_pos hη)
  have hU := hKc.uniformContinuousAt_of_continuousAt Ψ hKcont
    (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_uniformity_dist.1 hU
  filter_upwards [ev_le_of_tendsto (hY δ hδ) (half_pos hη)] with n hn
  have hsub : {w | ¬ dist (Ψ (Yn n w)) (Ψ (Y w)) < ε} ⊆
      {w | Y w ∉ K} ∪ {w | ¬ dist (Yn n w) (Y w) < δ} := by
    intro w hw
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc hw
    have h1 : dist (Y w) (Yn n w) < δ := by rw [dist_comm]; exact hc.2
    have := hδU h1 hc.1
    simp only [Set.mem_setOf_eq] at this
    rw [dist_comm] at this
    exact hw this
  calc μ {w | ¬ dist (Ψ (Yn n w)) (Ψ (Y w)) < ε}
      ≤ μ {w | Y w ∉ K} + μ {w | ¬ dist (Yn n w) (Y w) < δ} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hKm hn
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
end UnstructuredDemand.P2K
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.P2K
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
lemma memLp_abs_of_rpow' {μ : Measure Ω} (D : Ω → ℝ) {p : ℝ} (hp : 0 < p)
    (h : Integrable (fun w => Real.rpow |D w| p) μ) :
    MemLp (fun w => |D w|) (ENNReal.ofReal p) μ := by
  have hm : AEStronglyMeasurable (fun w => |D w|) μ := by
    have h1 := h.aestronglyMeasurable
    have hc : Continuous (fun t : ℝ => Real.rpow t p⁻¹) := by
      exact Real.continuous_rpow_const (inv_nonneg.2 hp.le)
    have := hc.comp_aestronglyMeasurable h1
    refine this.congr (Eventually.of_forall fun w => ?_)
    simp only [Function.comp_apply]
    exact Real.rpow_rpow_inv (abs_nonneg _) hp.ne'
  rw [← integrable_norm_rpow_iff hm (by simpa using hp) ENNReal.ofReal_ne_top]
  refine h.congr (Eventually.of_forall fun w => ?_)
  simp [ENNReal.toReal_ofReal hp.le, abs_abs]
end UnstructuredDemand.P2K
open Matrix
namespace UnstructuredDemand.P2
variable {m k : ℕ}
lemma dot_mulVec_symm (A : Mat m m) (hA : A.transpose = A) (x y : Vec m) :
    dotProduct x (A.mulVec y) = dotProduct y (A.mulVec x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, dotProduct_comm]
lemma dot_mulVec_transpose (B : Mat m k) (x : Vec m) (y : Vec k) :
    dotProduct x (B.mulVec y) = dotProduct (B.transpose.mulVec x) y := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
lemma quad_sub (A : Mat m m) (hA : A.transpose = A) (x y : Vec m) :
    quadForm A (x - y) = quadForm A x - 2 * dotProduct x (A.mulVec y) + quadForm A y := by
  unfold quadForm
  rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    dot_mulVec_symm A hA y x]
  ring
lemma inv_symm (A : Mat m m) (hA : A.transpose = A) : (A⁻¹).transpose = A⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, hA]
/-- `quadForm A (A⁻¹ z) = quadForm A⁻¹ z` and `x ⬝ A (A⁻¹ z) = x ⬝ z`. -/
lemma quad_inv (A : Mat m m) (hA : A.transpose = A) (hu : IsUnit A.det) (z : Vec m) :
    quadForm A (A⁻¹.mulVec z) = quadForm A⁻¹ z := by
  unfold quadForm
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec, dotProduct_comm]
lemma dot_inv (A : Mat m m) (hu : IsUnit A.det) (x z : Vec m) :
    dotProduct x (A.mulVec (A⁻¹.mulVec z)) = dotProduct x z := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
/-- The constrained minimization behind Proposition 2. -/
theorem min_variance_alg {dz dm dγ τ : ℕ} (V : Mat dz dz) (G : Mat dz dγ) (K : Vec dz)
    (gk : Vec dγ) (M : Fin τ → Mat dm dγ) (W : Fin τ → Mat dm dm)
    (hVs : V.transpose = V) (hVu : IsUnit V.det) (hVp : ∀ x, 0 ≤ quadForm V x)
    (hWs : ∀ t, (W t).transpose = W t) (hWu : ∀ t, IsUnit (W t).det)
    (hWp : ∀ t x, 0 ≤ quadForm (W t) x)
    (hHu : IsUnit (G.transpose * V⁻¹ * G + ∑ t, (M t).transpose * (W t)⁻¹ * M t).det)
    (c : Vec dz) (d : Fin τ → Vec dm)
    (hcd : gk - G.transpose.mulVec c - ∑ t, (M t).transpose.mulVec (d t) = 0) :
    quadForm (G.transpose * V⁻¹ * G + ∑ t, (M t).transpose * (W t)⁻¹ * M t)⁻¹
        (gk - (G.transpose * V⁻¹).mulVec K) - quadForm V⁻¹ K ≤
      quadForm V c - 2 * dotProduct c K + ∑ t, quadForm (W t) (d t) := by
  set H := G.transpose * V⁻¹ * G + ∑ t, (M t).transpose * (W t)⁻¹ * M t with hH
  set h := gk - (G.transpose * V⁻¹).mulVec K with hh
  set lv := H⁻¹.mulVec h with hl
  have hHl : H.mulVec lv = h := by
    rw [hl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hHu, Matrix.one_mulVec]
  set ct := c - V⁻¹.mulVec K with hct
  have h1 := hVp (ct - V⁻¹.mulVec (G.mulVec lv))
  have h2 := fun t => hWp t (d t - (W t)⁻¹.mulVec ((M t).mulVec lv))
  rw [quad_sub V hVs, quad_inv V hVs hVu, dot_inv V hVu] at h1
  have h2' : ∀ t, 0 ≤ quadForm (W t) (d t) - 2 * dotProduct (d t) ((M t).mulVec lv) +
      quadForm (W t)⁻¹ ((M t).mulVec lv) := fun t => by
    have := h2 t
    rwa [quad_sub (W t) (hWs t), quad_inv (W t) (hWs t) (hWu t), dot_inv (W t) (hWu t)] at this
  have hsum := Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) => h2' t
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  have hcon : G.transpose.mulVec ct + ∑ t, (M t).transpose.mulVec (d t) = h := by
    rw [sub_eq_zero] at hcd
    rw [hct, hh, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec, ← hcd]; abel
  have hquadH : quadForm V⁻¹ (G.mulVec lv) + ∑ t, quadForm (W t)⁻¹ ((M t).mulVec lv) =
      dotProduct lv (H.mulVec lv) := by
    rw [hH, Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum]
    unfold quadForm
    congr 1
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dot_mulVec_transpose G.transpose lv, Matrix.transpose_transpose]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dot_mulVec_transpose (M t).transpose lv, Matrix.transpose_transpose]
  have hlin : dotProduct ct (G.mulVec lv) + ∑ t, dotProduct (d t) ((M t).mulVec lv) =
      dotProduct h lv := by
    rw [← hcon, add_dotProduct, sum_dotProduct]
    congr 1
    · rw [dot_mulVec_transpose]
    · exact Finset.sum_congr rfl fun t _ => by rw [dot_mulVec_transpose]
  have hct' : quadForm V ct = quadForm V c - 2 * dotProduct c K + quadForm V⁻¹ K := by
    rw [hct, quad_sub V hVs, quad_inv V hVs hVu, dot_inv V hVu]
  have hfinal : quadForm H⁻¹ h = dotProduct h lv := rfl
  have hlh : dotProduct lv (H.mulVec lv) = dotProduct h lv := by
    rw [hHl, dotProduct_comm]
  have hs2 : ∑ t, 2 * dotProduct (d t) ((M t).mulVec lv) =
      2 * ∑ t, dotProduct (d t) ((M t).mulVec lv) := by rw [Finset.mul_sum]
  rw [hfinal]
  rw [hs2] at hsum
  linarith [hquadH, hlin, hct', hlh]
end UnstructuredDemand.P2
open MeasureTheory Filter
namespace UnstructuredDemand.P2
lemma ae_eq_of_setIntegral_eq_meas {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ) (f g : Ω → ℝ)
    (hf : Measurable[m] f) (hg : Measurable[m] g)
    (h : ∀ A, MeasurableSet[m] A → ∫ w in A, f w ∂μ = ∫ w in A, g w ∂μ) : f =ᵐ[μ] g := by
  have key : ∀ M : ℕ, (f ⁻¹' Set.Icc (-(M : ℝ)) M ∩ g ⁻¹' Set.Icc (-(M : ℝ)) M).indicator f =ᵐ[μ]
      (f ⁻¹' Set.Icc (-(M : ℝ)) M ∩ g ⁻¹' Set.Icc (-(M : ℝ)) M).indicator g := by
    intro M
    set B := f ⁻¹' Set.Icc (-(M : ℝ)) M ∩ g ⁻¹' Set.Icc (-(M : ℝ)) M with hB
    have hBm : MeasurableSet[m] B := MeasurableSet.inter (hf measurableSet_Icc) (hg measurableSet_Icc)
    have hfi : Measurable[m] (B.indicator f) := hf.indicator hBm
    have hgi : Measurable[m] (B.indicator g) := hg.indicator hBm
    have hfb : ∀ w, ‖B.indicator f w‖ ≤ M := fun w => by
      by_cases hw : w ∈ B
      · rw [Set.indicator_of_mem hw, Real.norm_eq_abs]; exact abs_le.2 hw.1
      · rw [Set.indicator_of_notMem hw, norm_zero]; positivity
    have hgb : ∀ w, ‖B.indicator g w‖ ≤ M := fun w => by
      by_cases hw : w ∈ B
      · rw [Set.indicator_of_mem hw, Real.norm_eq_abs]; exact abs_le.2 hw.2
      · rw [Set.indicator_of_notMem hw, norm_zero]; positivity
    have hfI : Integrable (B.indicator f) μ :=
      Integrable.of_bound (hfi.mono hm le_rfl).aestronglyMeasurable M (Eventually.of_forall hfb)
    have hgI : Integrable (B.indicator g) μ :=
      Integrable.of_bound (hgi.mono hm le_rfl).aestronglyMeasurable M (Eventually.of_forall hgb)
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hm (fun s _ _ => hfI.integrableOn)
      (fun s _ _ => hgI.integrableOn) (fun s hs _ => ?_) hfi.aestronglyMeasurable
      hgi.aestronglyMeasurable
    rw [setIntegral_indicator (hm _ hBm), setIntegral_indicator (hm _ hBm)]
    exact h _ (hs.inter hBm)
  filter_upwards [ae_all_iff.2 key] with w hw
  obtain ⟨M, hM⟩ := exists_nat_ge (max |f w| |g w|)
  have hmem : w ∈ f ⁻¹' Set.Icc (-(M : ℝ)) M ∩ g ⁻¹' Set.Icc (-(M : ℝ)) M :=
    ⟨abs_le.1 ((le_max_left _ _).trans hM), abs_le.1 ((le_max_right _ _).trans hM)⟩
  have := hw M
  rwa [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem] at this
lemma quadForm_smul_vec {k : ℕ} (A : Mat k k) (c : ℝ) (x : Vec k) :
    quadForm A (c • x) = c ^ 2 * quadForm A x := by
  unfold quadForm
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
lemma quadForm_smul_mat {k : ℕ} (A : Mat k k) (c : ℝ) (x : Vec k) :
    quadForm (c • A) x = c * quadForm A x := by
  unfold quadForm
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
/-- A positive bottom Rayleigh quotient gives positive definiteness. -/
lemma quad_pos_of_minEigenvalue {k : ℕ} (A : Mat k k) (ε : ℝ) (hε : 0 < ε)
    (h : ε ≤ minEigenvalue A) (x : Vec k) (hx : x ≠ 0) : 0 < quadForm A x := by
  have hbdd : BddBelow {r : ℝ | ∃ x : Vec k, ‖x‖ = 1 ∧ r = quadForm A x} := by
    by_contra hb
    have := Real.sInf_of_not_bddBelow hb
    unfold minEigenvalue at h
    rw [this] at h; linarith
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hmem : quadForm A (‖x‖⁻¹ • x) ∈ {r : ℝ | ∃ x : Vec k, ‖x‖ = 1 ∧ r = quadForm A x} :=
    ⟨‖x‖⁻¹ • x, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne'], rfl⟩
  have h1 := csInf_le hbdd hmem
  unfold minEigenvalue at h
  rw [quadForm_smul_vec] at h1
  have h2 : 0 < (‖x‖⁻¹) ^ 2 * quadForm A x := lt_of_lt_of_le hε (h.trans h1)
  have h3 : 0 < (‖x‖⁻¹) ^ 2 := by positivity
  exact pos_of_mul_pos_right h2 h3.le
lemma quad_nonneg_of_pos {k : ℕ} (A : Mat k k) (hpos : ∀ x : Vec k, x ≠ 0 → 0 < quadForm A x)
    (x : Vec k) : 0 ≤ quadForm A x := by
  by_cases hx : x = 0
  · simp [hx, quadForm]
  · exact (hpos x hx).le
lemma isUnit_of_quad_pos {k : ℕ} (A : Mat k k) (hpos : ∀ x : Vec k, x ≠ 0 → 0 < quadForm A x) :
    IsUnit A.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  by_contra hne
  have hz : x - y ≠ 0 := sub_ne_zero.2 hne
  have := hpos _ hz
  unfold quadForm at this
  rw [Matrix.mulVec_sub, hxy, sub_self, dotProduct_zero] at this
  exact lt_irrefl _ this
end UnstructuredDemand.P2
namespace UnstructuredDemand.P2
variable {Ω : Type*} [MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
lemma conditioning_le (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    (hA1 : Case1Assumption1 E μ) : E.conditioning ≤ ‹MeasurableSpace Ω› := by
  obtain ⟨-, -, -, -, -, -, -, hmkt, -, ⟨dχ, χ, hχ, hcond⟩, -⟩ := hA1
  rw [hcond]
  exact iSup_le fun t => (hχ.comp (hmkt.1 t)).comap_le
lemma microCov_symm (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA1 : Case1Assumption1 E μ) :
    ∀ᵐ w ∂μ, ∀ t, (E.microCov t w).transpose = E.microCov t w := by
  have hm := conditioning_le E μ hA1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hSm, -, -, -, hcov, -⟩ := hA1
  have h : ∀ t j k, (fun w => E.microCov t w j k) =ᵐ[μ] (fun w => E.microCov t w k j) := by
    intro t j k
    refine ae_eq_of_setIntegral_eq_meas (m := E.conditioning) μ hm _ _ (hSm t j k) (hSm t k j)
      fun A hA => ?_
    rw [← hcov t 0 A hA j k, ← hcov t 0 A hA k j]
    congr 1; funext w; ring
  have hall : ∀ᵐ w ∂μ, ∀ t j k, E.microCov t w j k = E.microCov t w k j :=
    ae_all_iff.2 fun t => ae_all_iff.2 fun j => ae_all_iff.2 fun k => h t j k
  filter_upwards [hall] with w hw t
  ext j k
  rw [Matrix.transpose_apply, hw t k j]
/-- Proposition 2, second part: the weights (31) minimize the class variance. -/
theorem variance_lower_bound (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA1 : Case1Assumption1 E μ) (c : Ω → Vec dz)
    (d : Ω → Fin τ → Vec dm) (hcd : Case1OrthogonalWeights E μ c d) :
    ∀ᵐ w ∂μ, case1Variance E μ w ≤ case1ClassVariance E μ c d w := by
  have hsym := microCov_symm E μ hA1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hVpd, ε, hε, hae, hr⟩ := hA1
  have hVs : (case1V E μ).transpose = case1V E μ := by
    have h := hVpd.1
    unfold Matrix.IsHermitian at h
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  filter_upwards [hsym, hae, hcd.2.2] with w hs ⟨hSe, hHe⟩ hortho
  have hWpos : ∀ t, ∀ x : Vec dm, x ≠ 0 → 0 < quadForm ((E.r t) • E.microCov t w) x := by
    intro t x hx
    rw [quadForm_smul_mat]
    exact mul_pos (hr t).1 (quad_pos_of_minEigenvalue _ ε hε (hSe t) x hx)
  have hHpos : ∀ x : Vec dγ, x ≠ 0 → 0 < quadForm (case1H E μ w) x :=
    fun x hx => quad_pos_of_minEigenvalue _ ε hε hHe x hx
  have key := min_variance_alg (case1V E μ) (case1G E μ) (case1K E μ) (case1KGradientMean E μ)
    (fun t => case1M E t w) (fun t => (E.r t) • E.microCov t w) hVs
    (isUnit_of_quad_pos _ hVpd.2) (quad_nonneg_of_pos _ hVpd.2)
    (fun t => by rw [Matrix.transpose_smul, hs t]) (fun t => isUnit_of_quad_pos _ (hWpos t))
    (fun t => quad_nonneg_of_pos _ (hWpos t)) (isUnit_of_quad_pos _ hHpos) (c w) (fun t => d w t)
    hortho
  unfold case1Variance case1ClassVariance
  simp only [quadForm_smul_mat] at key
  have e1 : case1h E μ = case1KGradientMean E μ -
      ((case1G E μ).transpose * (case1V E μ)⁻¹).mulVec (case1K E μ) := rfl
  rw [e1]
  unfold case1H
  linarith
end UnstructuredDemand.P2
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.P2K
open UnstructuredDemand.P7
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
/-- Everything we use from the aggregate part and the micro-model envelope of Assumption 1. -/
structure AggPack (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω) where
  N : Set (Vec dγ)
  kF : Vec dγ → Vec dMarket → Vec 1
  mF : Vec dγ → Vec dMarket → Vec dz
  Dk : ℕ → Ω → ℝ
  Dm : ℕ → Ω → ℝ
  Dt : Fin τ → Ω → ℝ
  hNΓ : N ⊆ E.Γ
  kFam : IIDFam μ E.marketState N E.γ0 kF Dk
  mFam : IIDFam μ E.marketState N E.γ0 mF Dm
  hk : ∀ i g w, E.marketK i g w = kF g (E.marketState i w) 0
  hm : ∀ i g w, E.aggregateMoment i g w = mF g (E.marketState i w)
  hmean0 : ∀ a, ∫ w, E.aggregateMoment 0 E.γ0 w a ∂μ = 0
  hDt : ∀ t, MemLp (Dt t) 2 μ
  goodT : ∀ᵐ w ∂μ, ∀ t, ContDiffOn ℝ 2 (fun g => E.microModel t g w) N ∧ ∀ g ∈ N,
    ‖E.microModel t g w‖ ≤ Dt t w ∧ ‖fderiv ℝ (fun g => E.microModel t g w) g‖ ≤ Dt t w ∧
      ‖fderiv ℝ (fderiv ℝ (fun g => E.microModel t g w)) g‖ ≤ Dt t w
lemma memLp_two_of_rpow4 {μ : Measure Ω} [IsProbabilityMeasure μ] (D : Ω → ℝ)
    (h : Integrable (fun w => Real.rpow |D w| 4) μ) : MemLp (fun w => |D w|) 2 μ := by
  have := memLp_abs_of_rpow' (μ := μ) D (by norm_num) h
  refine this.mono_exponent ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
theorem aggPack (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA1 : Case1Assumption1 E μ) : Nonempty (AggPack E μ) := by
  obtain ⟨-, -, -, -, -, -, -, ⟨hξm, hind, hid, kFun, mFun, hfm, hrep⟩, hmean, -, -, -, -, -, -, -,
    ⟨N, hNo, hγN, hNΓ, ⟨Dk, hDk⟩, ⟨Dm, hDm⟩, ⟨Dt, hDt⟩⟩, -⟩ := hA1
  have hk : ∀ i g w, E.marketK i g w = (fun (g : Vec dγ) (x : Vec dMarket) (_ : Fin 1) => kFun g x)
      g (E.marketState i w) 0 := fun i g w => (hrep i g w).1
  have hm : ∀ i g w, E.aggregateMoment i g w = mFun g (E.marketState i w) := fun i g w =>
    (hrep i g w).2
  refine ⟨⟨N, fun g x _ => kFun g x, mFun, fun i w => |Dk i w|, fun i w => |Dm i w|,
    fun t w => |Dt t w|, hNΓ, ⟨hξm, hind, fun i => (hid i).symm, hNo, hγN,
      fun g hg => measurable_pi_lambda _ fun _ => (hfm g (hNΓ hg)).1, fun i => ?_,
      memLp_two_of_rpow4 _ (hDk 0).1⟩,
    ⟨hξm, hind, fun i => (hid i).symm, hNo, hγN, fun g hg => (hfm g (hNΓ hg)).2, fun i => ?_,
      memLp_two_of_rpow4 _ (hDm 0).1⟩, hk, hm, fun a => ?_,
    fun t => memLp_two_of_rpow4 _ (hDt t).1, ?_⟩⟩
  · filter_upwards [(hDk i).2] with w hw
    have hf : (fun g => fun _ : Fin 1 => E.marketK i g w) =
        fun g => (fun (g : Vec dγ) (x : Vec dMarket) (_ : Fin 1) => kFun g x) g (E.marketState i w) := by
      funext g j; exact hk i g w
    rw [hf] at hw
    refine ⟨hw.2.1, fun g hg => ⟨?_, (hw.2.2 g hg).2.1.trans (le_abs_self _),
      (hw.2.2 g hg).2.2.trans (le_abs_self _)⟩⟩
    have h1 := (hw.2.2 g hg).1
    have e : (fun _ : Fin 1 => E.marketK i g w) = fun _ => kFun g (E.marketState i w) :=
      funext fun _ => (hrep i g w).1
    simp only [e] at h1
    exact h1.trans (le_abs_self _)
  · filter_upwards [(hDm i).2] with w hw
    have hf : (fun g => E.aggregateMoment i g w) = fun g => mFun g (E.marketState i w) := by
      funext g; exact hm i g w
    rw [hf] at hw
    refine ⟨hw.2.1, fun g hg => ⟨?_, (hw.2.2 g hg).2.1.trans (le_abs_self _),
      (hw.2.2 g hg).2.2.trans (le_abs_self _)⟩⟩
    have h1 := (hw.2.2 g hg).1
    simp only [hm i g w] at h1
    exact h1.trans (le_abs_self _)
  · have := congrFun hmean a
    simpa [case1AggregateMean] using this
  · filter_upwards [ae_all_iff.2 fun t => (hDt t).2] with w hw t
    exact ⟨(hw t).2.1, fun g hg => ⟨((hw t).2.2 g hg).1.trans (le_abs_self _),
      ((hw t).2.2 g hg).2.1.trans (le_abs_self _), ((hw t).2.2 g hg).2.2.trans (le_abs_self _)⟩⟩
end UnstructuredDemand.P2K
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.P2K
open UnstructuredDemand.P7
lemma vecMean_range {d : ℕ} (x : ℕ → Vec d) (n : ℕ) (a : Fin d) :
    vecMean (fun i : Fin n => x i) a = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, x i a := by
  unfold vecMean
  rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Fin.sum_univ_eq_sum_range (fun i => x i a)]
lemma scalarMean_range (x : ℕ → ℝ) (n : ℕ) :
    scalarMean (fun i : Fin n => x i) = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, x i := by
  unfold scalarMean
  rw [Fin.sum_univ_eq_sum_range x]
lemma matrixMean_range {p r : ℕ} (A : ℕ → Mat p r) (n : ℕ) (a : Fin p) (b : Fin r) :
    matrixMean (fun i : Fin n => A i) a b = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, A i a b := by
  unfold matrixMean
  rw [Matrix.smul_apply, smul_eq_mul]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun i => A i a b)]
  exact Matrix.sum_apply a b _ _
lemma partial_lip {d : ℕ} (F : Vec d → ℝ) (B : Set (Vec d)) (hBc : Convex ℝ B)
    (hF2 : ∀ l, ∀ g ∈ B, DifferentiableAt ℝ (fun g => fderiv ℝ F g (Pi.single l 1)) g)
    {L : ℝ} (hL : 0 ≤ L)
    (hH : ∀ g ∈ B, ∀ l m, |fderiv ℝ (fun g => fderiv ℝ F g (Pi.single l 1)) g (Pi.single m 1)| ≤ L)
    {a x : Vec d} (ha : a ∈ B) (hx : x ∈ B) (l : Fin d) :
    |fderiv ℝ F x (Pi.single l 1) - fderiv ℝ F a (Pi.single l 1)| ≤ d * L * ‖x - a‖ := by
  have := hBc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fun g => fderiv ℝ F g (Pi.single l 1)) (fun g hg => hF2 l g hg)
    (fun g hg => clm_norm_le_of_entries _ hL fun m => hH g hg l m) ha hx
  simpa [Real.norm_eq_abs] using this
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
lemma TP.congr_wp1 {Y Z : ℕ → Ω → ℝ} (hY : TP μ Y)
    (h : WithProbabilityOne μ (fun n w => Y n w = Z n w)) : TP μ Z := by
  rw [TP_iff_wp1] at hY ⊢
  intro ε hε
  refine wp1_mono (fun n w hw => ?_) (wp1_and h (hY ε hε))
  rw [← hw.1]; exact hw.2
lemma TP.of_norm {d : ℕ} {γHat : ℕ → Ω → Vec d} {γ0 : Vec d}
    (hγ : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => ‖γHat n w - γ0‖ < δ)) :
    TP μ (fun n w => ‖γHat n w - γ0‖) := by
  rw [TP_iff_wp1]
  intro ε hε
  refine wp1_mono (fun n w hw => ?_) (hγ ε hε)
  rwa [abs_of_nonneg (norm_nonneg _)]
end UnstructuredDemand.P2K
open Filter Topology Set MeasureTheory
namespace UnstructuredDemand.C2E
/-- A measurable envelope: the supremum over a countable dense subset. -/
lemma supEnv {P Y : Type*} [TopologicalSpace P] [TopologicalSpace.SeparableSpace P]
    [MeasurableSpace Y] (B : Set P) (hB : IsOpen B) (F : P → Y → ℝ)
    (hF : ∀ g ∈ B, Measurable (F g)) :
    ∃ S : Y → ℝ, Measurable S ∧ (∀ y, 0 ≤ S y) ∧
      ∀ y, ContinuousOn (fun g => F g y) B → ∀ D : ℝ, 0 ≤ D → (∀ g ∈ B, |F g y| ≤ D) →
        S y ≤ D ∧ ∀ g ∈ B, |F g y| ≤ S y := by
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense P
  have : Countable ↥(Q ∩ B) := (hQc.mono inter_subset_left).to_subtype
  refine ⟨fun y => (⨆ q : ↥(Q ∩ B), ENNReal.ofReal |F q y|).toReal, ?_,
    fun y => ENNReal.toReal_nonneg, ?_⟩
  · exact (Measurable.iSup (ι := ↥(Q ∩ B))
      (f := fun q y => ENNReal.ofReal |F (q : P) y|)
      fun q => ((hF (q : P) q.2.2).abs).ennreal_ofReal).ennreal_toReal
  · intro y hc D hD hb
    have hle : (⨆ q : ↥(Q ∩ B), ENNReal.ofReal |F q y|) ≤ ENNReal.ofReal D :=
      iSup_le fun q => ENNReal.ofReal_le_ofReal (hb q q.2.2)
    have hfin : (⨆ q : ↥(Q ∩ B), ENNReal.ofReal |F q y|) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    refine ⟨?_, ?_⟩
    · calc _ ≤ (ENNReal.ofReal D).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        _ = D := ENNReal.toReal_ofReal hD
    · have hqq : ∀ q ∈ Q ∩ B, |F q y| ≤ (⨆ q : ↥(Q ∩ B), ENNReal.ofReal |F q y|).toReal := by
        intro q hq
        have h1 := le_iSup (fun q : ↥(Q ∩ B) => ENNReal.ofReal |F q y|) ⟨q, hq⟩
        have h2 := ENNReal.toReal_mono hfin h1
        rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at h2
      intro g hg
      have hcl : g ∈ closure (B ∩ Q) := hQd.open_subset_closure_inter hB hg
      have : (𝓝[B ∩ Q] g).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
      have ht : Tendsto (fun g => |F g y|) (𝓝[B ∩ Q] g) (𝓝 |F g y|) :=
        ((hc g hg).mono inter_subset_left).abs
      refine le_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact hqq q ⟨hq.2, hq.1⟩
/-- A measurable Lipschitz constant on an open set. -/
lemma lipEnv {Y : Type*} [MeasurableSpace Y] {d J : ℕ} (B : Set (Vec d)) (hB : IsOpen B)
    (V : Vec d → Y → (Fin J → ℝ)) (hV : ∀ g ∈ B, Measurable (V g)) :
    ∃ L : Y → ℝ, Measurable L ∧ (∀ y, 0 ≤ L y) ∧
      ∀ y, ContinuousOn (fun g => V g y) B → ∀ D : ℝ, 0 ≤ D →
        (∀ g ∈ B, ∀ g' ∈ B, ‖V g y - V g' y‖ ≤ D * ‖g - g'‖) →
        L y ≤ D ∧ ∀ g ∈ B, ∀ g' ∈ B, ‖V g y - V g' y‖ ≤ L y * ‖g - g'‖ := by
  set B2 : Set (Vec d × Vec d) := (B ×ˢ B) ∩ {p | p.1 ≠ p.2} with hB2
  have hB2o : IsOpen B2 := (hB.prod hB).inter (isOpen_ne_fun continuous_fst continuous_snd)
  obtain ⟨S, hSm, hS0, hS⟩ := supEnv B2 hB2o (fun p y => ‖V p.1 y - V p.2 y‖ / ‖p.1 - p.2‖)
    (fun p hp => (((hV p.1 hp.1.1).sub (hV p.2 hp.1.2)).norm).div_const _)
  refine ⟨S, hSm, hS0, fun y hc D hD hlip => ?_⟩
  have hc2 : ContinuousOn (fun p : Vec d × Vec d => ‖V p.1 y - V p.2 y‖ / ‖p.1 - p.2‖) B2 := by
    refine ContinuousOn.div ?_ (continuous_norm.comp (continuous_fst.sub continuous_snd)).continuousOn
      ?_
    · refine (ContinuousOn.sub ?_ ?_).norm
      · exact hc.comp continuous_fst.continuousOn fun p hp => hp.1.1
      · exact hc.comp continuous_snd.continuousOn fun p hp => hp.1.2
    · intro p hp; exact norm_ne_zero_iff.2 (sub_ne_zero.2 hp.2)
  have hb : ∀ p ∈ B2, |‖V p.1 y - V p.2 y‖ / ‖p.1 - p.2‖| ≤ D := by
    intro p hp
    have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hp.2)
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hpos]
    exact hlip p.1 hp.1.1 p.2 hp.1.2
  obtain ⟨h1, h2⟩ := hS y hc2 D hD hb
  refine ⟨h1, fun g hg g' hg' => ?_⟩
  by_cases hgg : g = g'
  · subst hgg; simp
  · have hpos : 0 < ‖g - g'‖ := norm_pos_iff.2 (sub_ne_zero.2 hgg)
    have := h2 (g, g') ⟨⟨hg, hg'⟩, hgg⟩
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hpos] at this
    exact this
end UnstructuredDemand.C2E
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace UnstructuredDemand.C2E
open UnstructuredDemand.P7 UnstructuredDemand.P2K
noncomputable def gridPt {d : ℕ} (γ0 : Vec d) (r : ℝ) (n : ℕ) (k : Fin d → ℤ) : Vec d :=
  fun l => γ0 l + r / n * (k l : ℝ)
noncomputable def grid (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d => Finset.Icc (-(n : ℤ)) n
lemma card_grid (d n : ℕ) : ((grid d n).card : ℝ) = (2 * n + 1 : ℝ) ^ d := by
  unfold grid
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  have : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [this]; push_cast; ring
lemma gridPt_near {d : ℕ} (γ0 : Vec d) {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) (k : Fin d → ℤ)
    (hk : k ∈ grid d n) : ‖gridPt γ0 r n k - γ0‖ ≤ r := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine (pi_norm_le_iff_of_nonneg hr.le).2 fun l => ?_
  have hkl := Fintype.mem_piFinset.1 hk l
  rw [Finset.mem_Icc] at hkl
  have h1 : |(k l : ℝ)| ≤ n := by
    rw [abs_le]; constructor <;> [exact_mod_cast hkl.1; exact_mod_cast hkl.2]
  simp only [gridPt, Pi.sub_apply, add_sub_cancel_left, Real.norm_eq_abs, abs_mul,
    abs_div, abs_of_pos hr, abs_of_pos hn']
  calc r / n * |(k l : ℝ)| ≤ r / n * n := by gcongr
    _ = r := by field_simp
lemma grid_approx {d : ℕ} (γ0 : Vec d) {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) (g : Vec d)
    (hg : ‖g - γ0‖ < r) : ∃ k ∈ grid d n, ‖g - gridPt γ0 r n k‖ ≤ r / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set x : Fin d → ℝ := fun l => (g l - γ0 l) * n / r with hx
  refine ⟨fun l => round (x l), ?_, ?_⟩
  · refine Fintype.mem_piFinset.2 fun l => Finset.mem_Icc.2 ?_
    have hgl : |g l - γ0 l| < r := by
      have := norm_le_pi_norm (g - γ0) l
      rw [Real.norm_eq_abs, Pi.sub_apply] at this; linarith
    have hxl : |x l| < n := by
      simp only [hx, abs_div, abs_mul, abs_of_pos hr, abs_of_pos hn']
      rw [div_lt_iff₀ hr]; nlinarith
    have hrd := abs_sub_round (x l)
    have h2 : |(round (x l) : ℝ)| < n + 1 := by
      have := abs_sub_abs_le_abs_sub (round (x l) : ℝ) (x l)
      rw [abs_sub_comm] at this; linarith
    have h3 : |round (x l)| < (n : ℤ) + 1 := by exact_mod_cast h2
    rw [abs_lt] at h3; constructor <;> omega
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
    simp only [gridPt, Pi.sub_apply, Real.norm_eq_abs]
    have hrd := abs_sub_round (x l)
    have e : g l - (γ0 l + r / n * (round (x l) : ℝ)) = r / n * (x l - round (x l)) := by
      simp only [hx]; field_simp; ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < r / n)]
    calc r / n * |x l - round (x l)| ≤ r / n * 1 := by gcongr; linarith
      _ = r / n := mul_one _
lemma abs_sum_mul_le {J : ℕ} (a e : Fin J → ℝ) (he : ∀ j, |e j| ≤ 1) :
    |∑ j, a j * e j| ≤ ((J : ℝ) + 1) * ‖a‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |a j * e j| ≤ ∑ _j : Fin J, ‖a‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        have h1 : |a j| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm a j
        nlinarith [abs_nonneg (a j), abs_nonneg (e j), he j, norm_nonneg a]
    _ = J * ‖a‖ := by simp
    _ ≤ ((J : ℝ) + 1) * ‖a‖ := by nlinarith [norm_nonneg a]
variable {Y C : Type*}
/-- The summand. -/
noncomputable def psi {d J : ℕ} (V : Vec d → Y → (Fin J → ℝ)) (e : Y × C → Fin J → ℝ)
    (γ0 g : Vec d) (x : Y × C) : ℝ :=
  ∑ j, (V g x.1 j - V γ0 x.1 j) * e x j
/-- The truncated summand. -/
noncomputable def Zf {d J : ℕ} (V : Vec d → Y → (Fin J → ℝ)) (e : Y × C → Fin J → ℝ)
    (L : Y → ℝ) (γ0 g : Vec d) (K : ℝ) (x : Y × C) : ℝ :=
  psi V e γ0 g x * (if L x.1 ≤ K then 1 else 0)
lemma ep_pointwise {d J : ℕ} (γ0 : Vec d) (ρ : ℝ) (V : Vec d → Y → (Fin J → ℝ))
    (e : Y × C → Fin J → ℝ) (L : Y → ℝ) (hL0 : ∀ y, 0 ≤ L y)
    (n : ℕ) (hn : 0 < n) (r K : ℝ) (hr : 0 < r) (hrρ : r < ρ) (hK : 0 < K)
    (x : ℕ → Y × C)
    (hx : ∀ i, (∀ j, |e (x i) j| ≤ 1) ∧ ∀ g g', ‖g - γ0‖ < ρ → ‖g' - γ0‖ < ρ →
      ‖V g (x i).1 - V g' (x i).1‖ ≤ L (x i).1 * ‖g - g'‖)
    (g : Vec d) (hg : ‖g - γ0‖ < r) :
    ∃ k ∈ grid d n, |(Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, psi V e γ0 g (x i)| ≤
      (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
          ((J : ℝ) + 1) * r * (L (x i).1 * (if K < L (x i).1 then 1 else 0)) +
        |(Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, Zf V e L γ0 (gridPt γ0 r n k) K (x i)| +
        ((J : ℝ) + 1) * K * r / Real.sqrt n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  obtain ⟨k, hk, hgk⟩ := grid_approx γ0 hr hn g hg
  refine ⟨k, hk, ?_⟩
  set g' := gridPt γ0 r n k
  have hg'0 : ‖g' - γ0‖ ≤ r := gridPt_near γ0 hr hn k hk
  set Jc : ℝ := (J : ℝ) + 1
  have hJc : 0 < Jc := by positivity
  have hsplit : ∀ i, psi V e γ0 g (x i) = Zf V e L γ0 g K (x i) +
      psi V e γ0 g (x i) * (if K < L (x i).1 then 1 else 0) := by
    intro i; unfold Zf
    by_cases h : L (x i).1 ≤ K
    · simp [h, not_lt.2 h]
    · simp [h, lt_of_not_ge h]
  have hbig : ∀ i, |psi V e γ0 g (x i) * (if K < L (x i).1 then 1 else 0)| ≤
      Jc * r * (L (x i).1 * (if K < L (x i).1 then 1 else 0)) := by
    intro i
    have h1 := abs_sum_mul_le (fun j => V g (x i).1 j - V γ0 (x i).1 j) (e (x i)) (hx i).1
    have h2 := (hx i).2 g γ0 (hg.trans hrρ) (by simp; linarith) 
    have h3 : ‖(fun j => V g (x i).1 j - V γ0 (x i).1 j)‖ ≤ L (x i).1 * r := by
      have : (fun j => V g (x i).1 j - V γ0 (x i).1 j) = V g (x i).1 - V γ0 (x i).1 := rfl
      rw [this]; exact h2.trans (mul_le_mul_of_nonneg_left hg.le (hL0 _))
    have hp : |psi V e γ0 g (x i)| ≤ Jc * (L (x i).1 * r) :=
      h1.trans (mul_le_mul_of_nonneg_left h3 hJc.le)
    by_cases h : K < L (x i).1
    · simp only [h, if_true, mul_one]; nlinarith
    · simp [h]
  have hlip : ∀ i, |Zf V e L γ0 g K (x i) - Zf V e L γ0 g' K (x i)| ≤ Jc * K * (r / n) := by
    intro i; unfold Zf
    by_cases h : L (x i).1 ≤ K
    · simp only [h, if_true, mul_one]
      have e1 : psi V e γ0 g (x i) - psi V e γ0 g' (x i) =
          ∑ j, (V g (x i).1 j - V g' (x i).1 j) * e (x i) j := by
        unfold psi; rw [← Finset.sum_sub_distrib]; congr 1; funext j; ring
      rw [e1]
      have h1 := abs_sum_mul_le (fun j => V g (x i).1 j - V g' (x i).1 j) (e (x i)) (hx i).1
      have h2 := (hx i).2 g g' (hg.trans hrρ) (lt_of_le_of_lt hg'0 hrρ)
      have h3 : ‖(fun j => V g (x i).1 j - V g' (x i).1 j)‖ ≤ K * (r / n) := by
        have : (fun j => V g (x i).1 j - V g' (x i).1 j) = V g (x i).1 - V g' (x i).1 := rfl
        rw [this]
        exact h2.trans (mul_le_mul h hgk (norm_nonneg _) hK.le)
      calc _ ≤ Jc * ‖(fun j => V g (x i).1 j - V g' (x i).1 j)‖ := h1
        _ ≤ Jc * (K * (r / n)) := mul_le_mul_of_nonneg_left h3 hJc.le
        _ = Jc * K * (r / n) := by ring
    · simp only [h, if_false, mul_zero, sub_zero, abs_zero]; positivity
  have hsum : (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, psi V e γ0 g (x i) =
      (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, Zf V e L γ0 g' K (x i) +
      ((Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, (Zf V e L γ0 g K (x i) - Zf V e L γ0 g' K (x i)) +
       (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
          psi V e γ0 g (x i) * (if K < L (x i).1 then 1 else 0)) := by
    have h1 : ∑ i ∈ Finset.range n, psi V e γ0 g (x i) = ∑ i ∈ Finset.range n, Zf V e L γ0 g K (x i) +
        ∑ i ∈ Finset.range n, psi V e γ0 g (x i) * (if K < L (x i).1 then 1 else 0) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => hsplit i
    rw [h1, Finset.sum_sub_distrib]; ring
  have hA : |(Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
      (Zf V e L γ0 g K (x i) - Zf V e L γ0 g' K (x i))| ≤ Jc * K * r / Real.sqrt n := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hsq)]
    have := Finset.abs_sum_le_sum_abs (fun i => Zf V e L γ0 g K (x i) - Zf V e L γ0 g' K (x i))
      (Finset.range n)
    have h2 : ∑ i ∈ Finset.range n, |Zf V e L γ0 g K (x i) - Zf V e L γ0 g' K (x i)| ≤
        n * (Jc * K * (r / n)) := by
      calc _ ≤ ∑ _i ∈ Finset.range n, Jc * K * (r / n) := Finset.sum_le_sum fun i _ => hlip i
        _ = n * (Jc * K * (r / n)) := by simp
    have h3 : (n : ℝ) * (Jc * K * (r / n)) = Jc * K * r := by field_simp
    have h4 : (Real.sqrt n)⁻¹ * (Jc * K * r) = Jc * K * r / Real.sqrt n := by ring
    calc _ ≤ (Real.sqrt n)⁻¹ * (Jc * K * r) := by
          rw [← h3]; exact mul_le_mul_of_nonneg_left (this.trans h2) (by positivity)
      _ = _ := h4
  have hB : |(Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
      psi V e γ0 g (x i) * (if K < L (x i).1 then 1 else 0)| ≤
      (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
          Jc * r * (L (x i).1 * (if K < L (x i).1 then 1 else 0)) := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hsq)]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => hbig i)) (by positivity)
  rw [hsum]
  have := abs_add_le ((Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, Zf V e L γ0 g' K (x i))
    ((Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, (Zf V e L γ0 g K (x i) - Zf V e L γ0 g' K (x i)) +
       (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
          psi V e γ0 g (x i) * (if K < L (x i).1 then 1 else 0))
  have := abs_add_le ((Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
      (Zf V e L γ0 g K (x i) - Zf V e L γ0 g' K (x i)))
    ((Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
          psi V e γ0 g (x i) * (if K < L (x i).1 then 1 else 0))
  linarith
end UnstructuredDemand.C2E
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace UnstructuredDemand.C2E
open UnstructuredDemand.P7 UnstructuredDemand.P2K
/-- Two-sided Hoeffding for a normalized sum of bounded centered independent variables. -/
lemma hoeff2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → ℝ) (hZm : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ) (B : ℝ) (hB : 0 < B)
    (hb : ∀ i, ∀ᵐ ω ∂μ, |Z i ω| ≤ B) (h0 : ∀ i, ∫ ω, Z i ω ∂μ = 0) (n : ℕ) (hn : 0 < n)
    (t : ℝ) (ht : 0 < t) :
    μ {ω | t ≤ |(Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, Z i ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * B ^ 2))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  set c : ℝ≥0 := (‖B - -B‖₊ / 2) ^ 2 with hcdef
  have hc : (c : ℝ) = B ^ 2 := by
    simp only [hcdef, NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs,
      NNReal.coe_ofNat]
    rw [show B - -B = 2 * B by ring, abs_of_pos (by positivity)]; ring
  have hsub : ∀ i, HasSubgaussianMGF (Z i) c μ := fun i =>
    hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hZm i).aemeasurable
      (by filter_upwards [hb i] with ω h
          exact ⟨by linarith [neg_abs_le (Z i ω)], (le_abs_self _).trans h⟩) (h0 i)
  have hindn : iIndepFun (fun i ω => -Z i ω) μ :=
    hind.comp (fun _ x => -x) (fun _ => measurable_neg)
  set s := t * Real.sqrt n with hs
  have hs0 : 0 ≤ s := by positivity
  have h1 := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hind (c := c) (n := n)
    (fun i _ => hsub i) hs0
  have h2 := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hindn (c := c) (n := n)
    (fun i _ => (hsub i).neg) hs0
  have hexp : -s ^ 2 / (2 * n * c) = -t ^ 2 / (2 * B ^ 2) := by
    rw [hc, hs, mul_pow, Real.sq_sqrt hn'.le]; field_simp
  rw [hexp] at h1 h2
  have hsubset : {ω | t ≤ |(Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, Z i ω|} ⊆
      {ω | s ≤ ∑ i ∈ Finset.range n, Z i ω} ∪ {ω | s ≤ ∑ i ∈ Finset.range n, -Z i ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, abs_mul, abs_inv, abs_of_pos hsq] at hω
    have : s ≤ |∑ i ∈ Finset.range n, Z i ω| := by
      rw [hs]; rw [inv_mul_eq_div, le_div_iff₀ hsq] at hω; linarith
    rcases le_abs'.1 this with h | h
    · right; simp only [Set.mem_setOf_eq, Finset.sum_neg_distrib]; linarith
    · left; exact h
  calc _ ≤ μ ({ω | s ≤ ∑ i ∈ Finset.range n, Z i ω} ∪
        {ω | s ≤ ∑ i ∈ Finset.range n, -Z i ω}) := measure_mono hsubset
    _ ≤ μ {ω | s ≤ ∑ i ∈ Finset.range n, Z i ω} + μ {ω | s ≤ ∑ i ∈ Finset.range n, -Z i ω} :=
        measure_union_le _ _
    _ = ENNReal.ofReal (μ.real {ω | s ≤ ∑ i ∈ Finset.range n, Z i ω}) +
        ENNReal.ofReal (μ.real {ω | s ≤ ∑ i ∈ Finset.range n, -Z i ω}) := by
        rw [ofReal_measureReal, ofReal_measureReal]
    _ ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * B ^ 2))) +
        ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * B ^ 2))) :=
        add_le_add (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h2)
    _ = ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * B ^ 2))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; ring_nf
lemma rate_ball {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    (γHat : ℕ → Ω → Vec d) (γ0 : Vec d)
    (hγ : StochLittleO μ (fun n w ↦ γHat n w - γ0) (inversePowerRate (1 / 4))) :
    WithProbabilityOne μ (fun n w => ‖γHat n w - γ0‖ < (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
  have hw := wp1_of_tim _ _ hγ 1 one_pos
  refine wp1_eventually ?_ hw
  filter_upwards [eventually_gt_atTop 0] with n hn w h
  simp only [sub_zero] at h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
  have hr : inversePowerRate (1 / 4) n = (n : ℝ) ^ (-(1 / 4 : ℝ)) := rfl
  rw [norm_smul, hr, norm_inv, Real.norm_eq_abs, abs_of_pos hpos, inv_mul_lt_iff₀ hpos,
    mul_one] at h
  exact h
lemma asym1 (p : ℝ) (hp : 2 < p) :
    Tendsto (fun n : ℕ => Real.sqrt n * (n : ℝ) ^ (-(1 / 4 : ℝ)) *
      ((n : ℝ) ^ (p / 8 / (p - 1))) ^ (1 - p)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-((p - 2) / 8))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn'.le, ← Real.rpow_add hn', ← Real.rpow_add hn']
  congr 1
  have : p - 1 ≠ 0 := by linarith
  field_simp; ring
lemma asym2 (d : ℕ) (c β : ℝ) (hc : 0 < c) (hβ : 0 < β) :
    Tendsto (fun n : ℕ => (2 * n + 1 : ℝ) ^ d * (2 * Real.exp (-(c * (n : ℝ) ^ β))))
      atTop (𝓝 0) := by
  have hf := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d : ℝ) / β) c hc
  have hu : Tendsto (fun n : ℕ => (n : ℝ) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop
  have h2 := (hf.comp hu).const_mul (3 ^ d * 2)
  rw [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [Function.comp_apply]
  rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hβ.ne', Real.rpow_natCast]
  have h3 : (2 * n + 1 : ℝ) ^ d ≤ 3 ^ d * (n : ℝ) ^ d := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have h4 : 0 ≤ 2 * Real.exp (-(c * (n : ℝ) ^ β)) := by positivity
  calc (2 * n + 1 : ℝ) ^ d * (2 * Real.exp (-(c * (n : ℝ) ^ β)))
      ≤ 3 ^ d * (n : ℝ) ^ d * (2 * Real.exp (-(c * (n : ℝ) ^ β))) :=
        mul_le_mul_of_nonneg_right h3 h4
    _ = 3 ^ d * 2 * ((n : ℝ) ^ d * Real.exp (-c * (n : ℝ) ^ β)) := by ring_nf
end UnstructuredDemand.C2E
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace UnstructuredDemand.C2E
open UnstructuredDemand.P7 UnstructuredDemand.P2K
variable {Ω Y C : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace C]
lemma trunc_le (L K p : ℝ) (hL : 0 ≤ L) (hK : 0 < K) (hp : 1 < p) :
    L * (if K < L then 1 else 0) ≤ L ^ p * K ^ (1 - p) := by
  split_ifs with h
  · rw [mul_one]
    have hL' : 0 < L := hK.trans h
    have h1 : K ^ (p - 1) ≤ L ^ (p - 1) := Real.rpow_le_rpow hK.le h.le (by linarith)
    have h2 : L ^ p = L * L ^ (p - 1) := by
      rw [← Real.rpow_one_add' hL'.le (by linarith)]; congr 1; ring
    have h3 : K ^ (1 - p) * K ^ (p - 1) = 1 := by
      rw [← Real.rpow_add hK]; simp
    have h4 : 0 < K ^ (1 - p) := Real.rpow_pos_of_pos hK _
    calc L = L * (K ^ (1 - p) * K ^ (p - 1)) := by rw [h3, mul_one]
      _ ≤ L * (K ^ (1 - p) * L ^ (p - 1)) := by gcongr
      _ = L ^ p * K ^ (1 - p) := by rw [h2]; ring
  · rw [mul_zero]; positivity
/-- The heavy part of the envelope is negligible. -/
lemma tail_wp1 (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : ℕ → Ω → Y × C)
    (hξ : ∀ i, Measurable (ξ i)) (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ)
    (L : Y → ℝ) (hLm : Measurable L) (hL0 : ∀ y, 0 ≤ L y)
    (p : ℝ) (hp : 2 < p) (hLp : Integrable (fun ω => L (ξ 0 ω).1 ^ p) μ)
    (A : ℝ) (hA : 0 ≤ A) (ε : ℝ) (hε : 0 < ε) :
    WithProbabilityOne μ (fun n w => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
      A * (n : ℝ) ^ (-(1 / 4 : ℝ)) * (L (ξ i w).1 *
        (if (n : ℝ) ^ (p / 8 / (p - 1)) < L (ξ i w).1 then 1 else 0)) < ε) := by
  unfold WithProbabilityOne
  set M := ∫ ω, L (ξ 0 ω).1 ^ p ∂μ with hM
  have hM0 : 0 ≤ M := integral_nonneg fun ω => Real.rpow_nonneg (hL0 _) _
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (ε⁻¹ * (A * M) *
      (Real.sqrt n * (n : ℝ) ^ (-(1 / 4 : ℝ)) * ((n : ℝ) ^ (p / 8 / (p - 1))) ^ (1 - p))))
      atTop (𝓝 0) := by
    have := ((asym1 p hp).const_mul (ε⁻¹ * (A * M)))
    rw [mul_zero] at this
    simpa using (ENNReal.tendsto_ofReal this)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set r : ℝ := (n : ℝ) ^ (-(1 / 4 : ℝ)) with hr
  set K : ℝ := (n : ℝ) ^ (p / 8 / (p - 1)) with hK
  have hr0 : 0 < r := Real.rpow_pos_of_pos hn' _
  have hK0 : 0 < K := Real.rpow_pos_of_pos hn' _
  set g : Y → ℝ := fun y => L y * (if K < L y then 1 else 0) with hg
  have hgm : Measurable g :=
    hLm.mul (Measurable.ite (measurableSet_lt measurable_const hLm) measurable_const
      measurable_const)
  have hg0 : ∀ y, 0 ≤ g y := fun y => mul_nonneg (hL0 y) (by split_ifs <;> norm_num)
  have hgle : ∀ y, g y ≤ L y ^ p * K ^ (1 - p) := fun y => trunc_le _ _ _ (hL0 y) hK0 (by linarith)
  have hLpm : Measurable fun x : Y × C => L x.1 ^ p := (hLm.comp measurable_fst).pow_const p
  have hLpi : ∀ i, Integrable (fun ω => L (ξ i ω).1 ^ p) μ := fun i =>
    ((hid i).comp hLpm).integrable_iff.2 hLp
  have hLpI : ∀ i, ∫ ω, L (ξ i ω).1 ^ p ∂μ = M := fun i => ((hid i).comp hLpm).integral_eq
  set X : ℕ → Ω → ℝ := fun i w => A * r * g (ξ i w).1 with hX
  have hXi : ∀ i, Integrable (X i) μ := fun i => by
    refine Integrable.mono' ((hLpi i).mul_const (A * r * K ^ (1 - p)))
      ((measurable_const.mul (hgm.comp (measurable_fst.comp (hξ i)))).aestronglyMeasurable)
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := hg0 (ξ i w).1; positivity)]
    have := hgle (ξ i w).1
    have hAr : 0 ≤ A * r := by positivity
    calc A * r * g (ξ i w).1 ≤ A * r * (L (ξ i w).1 ^ p * K ^ (1 - p)) :=
          mul_le_mul_of_nonneg_left this hAr
      _ = _ := by ring
  have hXint : ∀ i, ∫ w, X i w ∂μ ≤ A * r * K ^ (1 - p) * M := fun i => by
    rw [← hLpI i, ← integral_const_mul]
    refine integral_mono (hXi i) ((hLpi i).const_mul _) fun w => ?_
    have := hgle (ξ i w).1
    have hAr : 0 ≤ A * r := by positivity
    calc A * r * g (ξ i w).1 ≤ A * r * (L (ξ i w).1 ^ p * K ^ (1 - p)) :=
          mul_le_mul_of_nonneg_left this hAr
      _ = _ := by ring
  set R : Ω → ℝ := fun w => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i w with hR
  have hRi : Integrable R μ := (integrable_finset_sum _ fun i _ => hXi i).const_mul _
  have hR0 : 0 ≤ᵐ[μ] R := Eventually.of_forall fun w => by
    simp only [Pi.zero_apply, hR]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
    simp only [hX]; have := hg0 (ξ i w).1; positivity
  have hRint : ∫ w, R w ∂μ ≤ A * M * (Real.sqrt n * r * K ^ (1 - p)) := by
    simp only [hR]
    rw [integral_const_mul, integral_finset_sum _ fun i _ => hXi i]
    have h1 : ∑ i ∈ Finset.range n, ∫ w, X i w ∂μ ≤ n * (A * r * K ^ (1 - p) * M) := by
      calc _ ≤ ∑ _i ∈ Finset.range n, A * r * K ^ (1 - p) * M :=
            Finset.sum_le_sum fun i _ => hXint i
        _ = _ := by simp
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
    have h2 : (Real.sqrt n)⁻¹ * (n : ℝ) = Real.sqrt n := by
      rw [inv_mul_eq_div, div_eq_iff hsq.ne', Real.mul_self_sqrt hn'.le]
    calc (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, ∫ w, X i w ∂μ
        ≤ (Real.sqrt n)⁻¹ * (n * (A * r * K ^ (1 - p) * M)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((Real.sqrt n)⁻¹ * n) * (A * r * K ^ (1 - p) * M) := by ring
      _ = _ := by rw [h2]; ring
  have hmk := mul_meas_ge_le_integral_of_nonneg hR0 hRi ε
  have hset : {w | ¬ R w < ε} = {w | ε ≤ R w} := by ext w; simp
  show μ {w | ¬ R w < ε} ≤ _
  rw [hset, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc]
  rw [le_inv_mul_iff₀ hε]
  linarith
lemma meas_Zf {d J : ℕ} (V : Vec d → Y → (Fin J → ℝ)) (e : Y × C → Fin J → ℝ) (hem : Measurable e)
    (L : Y → ℝ) (hLm : Measurable L) (γ0 g : Vec d) (hg : Measurable (V g))
    (hγ0 : Measurable (V γ0)) (K : ℝ) : Measurable (Zf V e L γ0 g K) := by
  unfold Zf psi
  refine Measurable.mul (Finset.measurable_sum _ fun j _ => ?_)
    (Measurable.ite (measurableSet_le (hLm.comp measurable_fst) measurable_const)
      measurable_const measurable_const)
  exact (((measurable_pi_iff.1 hg j).comp measurable_fst).sub
    ((measurable_pi_iff.1 hγ0 j).comp measurable_fst)).mul ((measurable_pi_iff.1 hem j))
lemma exp_alg (n : ℕ) (hn : 0 < n) (p : ℝ) (hp : 2 < p) (J ε : ℝ) (hJ : 0 < J) :
    -ε ^ 2 / (2 * (J * (n : ℝ) ^ (p / 8 / (p - 1)) * (n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2) =
      -(ε ^ 2 / (2 * J ^ 2) * (n : ℝ) ^ (2 * ((p - 2) / (8 * (p - 1))))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set β := (p - 2) / (8 * (p - 1)) with hβ
  have h1 : (n : ℝ) ^ (p / 8 / (p - 1)) * (n : ℝ) ^ (-(1 / 4 : ℝ)) = ((n : ℝ) ^ β)⁻¹ := by
    rw [← Real.rpow_add hn', ← Real.rpow_neg hn'.le]
    congr 1
    have : p - 1 ≠ 0 := by linarith
    rw [hβ]; field_simp; ring
  have h2 : (n : ℝ) ^ (2 * β) = ((n : ℝ) ^ β) ^ 2 := by
    rw [mul_comm, Real.rpow_mul hn'.le]; norm_cast
  have hu : 0 < (n : ℝ) ^ β := Real.rpow_pos_of_pos hn' _
  rw [mul_assoc J, h1, h2]
  field_simp
/-- Truncated parts on the grid are uniformly small. -/
lemma grid_wp1 (μ : Measure Ω) [IsProbabilityMeasure μ] {d J : ℕ}
    (ξ : ℕ → Ω → Y × C) (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ) (γ0 : Vec d) (ρ : ℝ) (hρ : 0 < ρ)
    (V : Vec d → Y → (Fin J → ℝ)) (hVm : ∀ g, ‖g - γ0‖ < ρ → Measurable (V g))
    (e : Y × C → Fin J → ℝ) (hem : Measurable e) (L : Y → ℝ) (hLm : Measurable L)
    (hL0 : ∀ y, 0 ≤ L y) (p : ℝ) (hp : 2 < p)
    (hgood : ∀ᵐ ω ∂μ, ∀ i, (∀ j, |e (ξ i ω) j| ≤ 1) ∧ ∀ g g', ‖g - γ0‖ < ρ → ‖g' - γ0‖ < ρ →
        ‖V g (ξ i ω).1 - V g' (ξ i ω).1‖ ≤ L (ξ i ω).1 * ‖g - g'‖)
    (hmean : ∀ h : Y → ℝ, Measurable h → Integrable (fun ω => h (ξ 0 ω).1) μ → ∀ j,
        ∫ ω, h (ξ 0 ω).1 * e (ξ 0 ω) j ∂μ = 0)
    (ε : ℝ) (hε : 0 < ε) :
    WithProbabilityOne μ (fun n w => ∀ k ∈ grid d n,
      |(Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, Zf V e L γ0
        (gridPt γ0 ((n : ℝ) ^ (-(1 / 4 : ℝ))) n k) ((n : ℝ) ^ (p / 8 / (p - 1))) (ξ i w)| < ε) := by
  unfold WithProbabilityOne
  set c : ℝ := ε ^ 2 / (2 * ((J : ℝ) + 1) ^ 2) with hc
  set β : ℝ := (p - 2) / (8 * (p - 1)) with hβ
  have hc0 : 0 < c := by positivity
  have hβ0 : 0 < 2 * β := by
    have : 0 < p - 1 := by linarith
    have : 0 < p - 2 := by linarith
    positivity
  have hlim := ENNReal.tendsto_ofReal (asym2 d c (2 * β) hc0 hβ0)
  rw [ENNReal.ofReal_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => zero_le) ?_
  have hrlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hrlim.eventually (gt_mem_nhds hρ)] with n hn hrρ
  have hn0 : 0 < n := hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set r : ℝ := (n : ℝ) ^ (-(1 / 4 : ℝ)) with hr
  set K : ℝ := (n : ℝ) ^ (p / 8 / (p - 1)) with hK
  have hr0 : 0 < r := Real.rpow_pos_of_pos hn' _
  have hK0 : 0 < K := Real.rpow_pos_of_pos hn' _
  set B : ℝ := ((J : ℝ) + 1) * K * r with hB
  have hB0 : 0 < B := by positivity
  have hγ0ρ : ‖γ0 - γ0‖ < ρ := by simpa using hρ
  have hkey : ∀ k ∈ grid d n, μ {w | ε ≤ |(Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
      Zf V e L γ0 (gridPt γ0 r n k) K (ξ i w)|} ≤
      ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * B ^ 2))) := by
    intro k hk
    set g := gridPt γ0 r n k with hgdef
    have hgr : ‖g - γ0‖ ≤ r := gridPt_near γ0 hr0 hn0 k hk
    have hgρ : ‖g - γ0‖ < ρ := hgr.trans_lt hrρ
    have hZm : Measurable (Zf V e L γ0 g K) :=
      meas_Zf V e hem L hLm γ0 g (hVm g hgρ) (hVm γ0 hγ0ρ) K
    have hbd : ∀ x : Y × C, (∀ j, |e x j| ≤ 1) →
        (∀ g g', ‖g - γ0‖ < ρ → ‖g' - γ0‖ < ρ → ‖V g x.1 - V g' x.1‖ ≤ L x.1 * ‖g - g'‖) →
        |Zf V e L γ0 g K x| ≤ B := by
      intro x he hV
      unfold Zf
      split_ifs with hLK
      · rw [mul_one]
        unfold psi
        have h1 := abs_sum_mul_le (fun j => V g x.1 j - V γ0 x.1 j) (e x) he
        have h2 : ‖(fun j => V g x.1 j - V γ0 x.1 j)‖ ≤ L x.1 * ‖g - γ0‖ := hV g γ0 hgρ hγ0ρ
        have h3 : L x.1 * ‖g - γ0‖ ≤ K * r :=
          mul_le_mul hLK hgr (norm_nonneg _) hK0.le
        calc _ ≤ ((J : ℝ) + 1) * ‖(fun j => V g x.1 j - V γ0 x.1 j)‖ := h1
          _ ≤ ((J : ℝ) + 1) * (K * r) := by gcongr; exact h2.trans h3
          _ = B := by rw [hB]; ring
      · rw [mul_zero, abs_zero]; exact hB0.le
    have hb : ∀ i, ∀ᵐ ω ∂μ, |Zf V e L γ0 g K (ξ i ω)| ≤ B := fun i => by
      filter_upwards [hgood] with ω hω
      exact hbd _ (hω i).1 (hω i).2
    have h0 : ∀ i, ∫ ω, Zf V e L γ0 g K (ξ i ω) ∂μ = 0 := by
      intro i
      have hI := ((hid i).comp hZm).integral_eq
      simp only [Function.comp_def] at hI
      rw [hI]
      set h : Fin J → Y → ℝ := fun j y => (V g y j - V γ0 y j) * (if L y ≤ K then 1 else 0)
        with hh
      have hhm : ∀ j, Measurable (h j) := fun j =>
        (((measurable_pi_iff.1 (hVm g hgρ) j)).sub (measurable_pi_iff.1 (hVm γ0 hγ0ρ) j)).mul
          (Measurable.ite (measurableSet_le hLm measurable_const) measurable_const
            measurable_const)
      have hhb : ∀ j, ∀ᵐ ω ∂μ, |h j (ξ 0 ω).1| ≤ K * r := fun j => by
        filter_upwards [hgood] with ω hω
        simp only [hh]
        split_ifs with hLK
        · rw [mul_one]
          have h2 : ‖V g (ξ 0 ω).1 - V γ0 (ξ 0 ω).1‖ ≤ L (ξ 0 ω).1 * ‖g - γ0‖ :=
            (hω 0).2 g γ0 hgρ hγ0ρ
          have h1 : |V g (ξ 0 ω).1 j - V γ0 (ξ 0 ω).1 j| ≤ ‖V g (ξ 0 ω).1 - V γ0 (ξ 0 ω).1‖ := by
            have := norm_le_pi_norm (V g (ξ 0 ω).1 - V γ0 (ξ 0 ω).1) j
            simpa [Real.norm_eq_abs] using this
          exact h1.trans (h2.trans (mul_le_mul hLK hgr (norm_nonneg _) hK0.le))
        · rw [mul_zero, abs_zero]; positivity
      have hhi : ∀ j, Integrable (fun ω => h j (ξ 0 ω).1) μ := fun j =>
        Integrable.mono' (integrable_const (K * r))
          ((hhm j).comp (measurable_fst.comp (hξ 0))).aestronglyMeasurable
          (by filter_upwards [hhb j] with ω hω; rwa [Real.norm_eq_abs])
      have hpi : ∀ j, Integrable (fun ω => h j (ξ 0 ω).1 * e (ξ 0 ω) j) μ := fun j =>
        Integrable.mono' (integrable_const (K * r))
          (((hhm j).comp (measurable_fst.comp (hξ 0))).mul
            ((measurable_pi_iff.1 hem j).comp (hξ 0))).aestronglyMeasurable
          (by
            filter_upwards [hhb j, hgood] with ω hω hg'
            rw [Real.norm_eq_abs, abs_mul]
            have := (hg' 0).1 j
            have hkr : 0 ≤ K * r := by positivity
            calc |h j (ξ 0 ω).1| * |e (ξ 0 ω) j| ≤ (K * r) * 1 :=
                  mul_le_mul hω this (abs_nonneg _) hkr
              _ = K * r := mul_one _)
      have hfun : (fun ω => Zf V e L γ0 g K (ξ 0 ω)) =
          fun ω => ∑ j, h j (ξ 0 ω).1 * e (ξ 0 ω) j := by
        funext ω
        simp only [Zf, psi, hh, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfun, integral_finset_sum _ fun j _ => hpi j]
      exact Finset.sum_eq_zero fun j _ => hmean (h j) (hhm j) (hhi j) j
    have hindZ : iIndepFun (fun i ω => Zf V e L γ0 g K (ξ i ω)) μ :=
      hind.comp (fun _ x => Zf V e L γ0 g K x) (fun _ => hZm)
    exact hoeff2 μ (fun i ω => Zf V e L γ0 g K (ξ i ω)) (fun i => hZm.comp (hξ i)) hindZ B hB0
      hb h0 n hn0 ε hε
  have hsub : {w | ¬ ∀ k ∈ grid d n, |(Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
      Zf V e L γ0 (gridPt γ0 r n k) K (ξ i w)| < ε} ⊆ ⋃ k ∈ grid d n,
      {w | ε ≤ |(Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
        Zf V e L γ0 (gridPt γ0 r n k) K (ξ i w)|} := by
    intro w hw
    simp only [Set.mem_setOf_eq, not_forall, not_lt] at hw
    obtain ⟨k, hk, h⟩ := hw
    exact Set.mem_biUnion hk h
  have hexp : -ε ^ 2 / (2 * B ^ 2) = -(c * (n : ℝ) ^ (2 * β)) := by
    rw [hB, hK, hr, exp_alg n hn0 p hp _ ε (by positivity)]
  calc μ _ ≤ μ (⋃ k ∈ grid d n, {w | ε ≤ |(Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
        Zf V e L γ0 (gridPt γ0 r n k) K (ξ i w)|}) := measure_mono hsub
    _ ≤ ∑ k ∈ grid d n, μ {w | ε ≤ |(Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
        Zf V e L γ0 (gridPt γ0 r n k) K (ξ i w)|} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ grid d n, ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * B ^ 2))) :=
        Finset.sum_le_sum hkey
    _ = ENNReal.ofReal ((2 * n + 1 : ℝ) ^ d * (2 * Real.exp (-(c * (n : ℝ) ^ (2 * β))))) := by
        rw [Finset.sum_const, nsmul_eq_mul, hexp, ← card_grid d n,
          ENNReal.ofReal_mul (by positivity)]
        simp
end UnstructuredDemand.C2E
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace UnstructuredDemand.C2E
open UnstructuredDemand.P7 UnstructuredDemand.P2K
variable {Ω Y C : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace C]
/-- Stochastic equicontinuity of the centered weighted-residual empirical process. -/
theorem ep_vanish (μ : Measure Ω) [IsProbabilityMeasure μ] {d J : ℕ}
    (ξ : ℕ → Ω → Y × C) (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ) (γ0 : Vec d) (ρ : ℝ) (hρ : 0 < ρ)
    (V : Vec d → Y → (Fin J → ℝ)) (hVm : ∀ g, ‖g - γ0‖ < ρ → Measurable (V g))
    (e : Y × C → Fin J → ℝ) (hem : Measurable e) (L : Y → ℝ) (hLm : Measurable L)
    (hL0 : ∀ y, 0 ≤ L y)
    (p : ℝ) (hp : 2 < p) (hLp : Integrable (fun ω => L (ξ 0 ω).1 ^ p) μ)
    (hgood : ∀ᵐ ω ∂μ, ∀ i, (∀ j, |e (ξ i ω) j| ≤ 1) ∧ ∀ g g', ‖g - γ0‖ < ρ → ‖g' - γ0‖ < ρ →
        ‖V g (ξ i ω).1 - V g' (ξ i ω).1‖ ≤ L (ξ i ω).1 * ‖g - g'‖)
    (hmean : ∀ h : Y → ℝ, Measurable h → Integrable (fun ω => h (ξ 0 ω).1) μ → ∀ j,
        ∫ ω, h (ξ 0 ω).1 * e (ξ 0 ω) j ∂μ = 0)
    (γHat : ℕ → Ω → Vec d)
    (hγ : StochLittleO μ (fun n w ↦ γHat n w - γ0) (inversePowerRate (1 / 4))) :
    TP μ (fun n w => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
      ∑ j, (V (γHat n w) (ξ i w).1 j - V γ0 (ξ i w).1 j) * e (ξ i w) j) := by
  rw [TP_iff_wp1]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have hA := tail_wp1 μ ξ hξ hid L hLm hL0 p hp hLp ((J : ℝ) + 1) (by positivity) (ε / 3) hε3
  have hB := grid_wp1 μ ξ hξ hind hid γ0 ρ hρ V hVm e hem L hLm hL0 p hp hgood hmean (ε / 3) hε3
  have hR := rate_ball γHat γ0 hγ
  have hG := wp1_ae (μ := μ) hgood
  have hall := wp1_and (wp1_and hA hB) (wp1_and hR hG)
  refine wp1_eventually ?_ hall
  have hrlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hslim : Tendsto (fun n : ℕ => ((J : ℝ) + 1) / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1, hrlim.eventually (gt_mem_nhds hρ),
    hslim.eventually (gt_mem_nhds hε3)] with n hn hrρ hsm
  intro w ⟨⟨hAw, hBw⟩, hRw, hGw⟩
  have hn0 : 0 < n := hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn'' : (0 : ℝ) < n := by linarith
  set r : ℝ := (n : ℝ) ^ (-(1 / 4 : ℝ)) with hr
  set K : ℝ := (n : ℝ) ^ (p / 8 / (p - 1)) with hK
  have hr0 : 0 < r := Real.rpow_pos_of_pos hn'' _
  have hK0 : 0 < K := Real.rpow_pos_of_pos hn'' _
  obtain ⟨k, hk, hbd⟩ := ep_pointwise γ0 ρ V e L hL0 n hn0 r K hr0 hrρ hK0
    (fun i => ξ i w) hGw (γHat n w) hRw
  have hKr : K * r ≤ 1 := by
    have h1 : K * r = (n : ℝ) ^ (-((p - 2) / (8 * (p - 1)))) := by
      rw [hK, hr, ← Real.rpow_add hn'']
      congr 1
      have : p - 1 ≠ 0 := by linarith
      field_simp; ring
    rw [h1]
    refine Real.rpow_le_one_of_one_le_of_nonpos hn' ?_
    have : 0 < p - 1 := by linarith
    have : 0 < p - 2 := by linarith
    have : 0 < (p - 2) / (8 * (p - 1)) := by positivity
    linarith
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn''
  have hlast : ((J : ℝ) + 1) * K * r / Real.sqrt n < ε / 3 := by
    calc ((J : ℝ) + 1) * K * r / Real.sqrt n = ((J : ℝ) + 1) * (K * r) / Real.sqrt n := by ring
      _ ≤ ((J : ℝ) + 1) * 1 / Real.sqrt n := by gcongr
      _ = ((J : ℝ) + 1) / Real.sqrt n := by ring
      _ < ε / 3 := hsm
  have hk' := hBw k hk
  have : |(Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, psi V e γ0 (γHat n w) (ξ i w)| < ε := by
    linarith
  simpa [psi] using this
end UnstructuredDemand.C2E
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace UnstructuredDemand.C2E
open UnstructuredDemand.P7 UnstructuredDemand.P2K
variable {Ω : Type*} [MeasurableSpace Ω] {dγ J dθ de dObs : ℕ}
/-- Assumption 3 unpacked, with the envelopes kept on the common neighbourhood. -/
structure XPack (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) extends A3Pack E μ where
  kFun : Vec dγ → Vec dObs → ℝ
  hkm : ∀ g ∈ N, Measurable (kFun g)
  hkrep : ∀ i g w, E.counterfactual i g w = kFun g (E.obsState i w)
  hkenv : C2Envelope μ N (fun i w g ↦ fun _ : Fin 1 ↦ E.counterfactual i g w) 2
  hpenv : C2Envelope μ N (fun i w g ↦ E.probability i g w) 2
  p : ℝ
  hp : 2 < p
  hWenv : C1Envelope μ N (weightedChoiceJacobian E) p
  hd : 0 < dγ
  hJ : 0 < J
theorem xpack (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hA3 : Case2Assumption3 E μ) : Nonempty (XPack E μ) := by
  obtain ⟨hd, hJ, _, _, _, hmeas, hind, hid, ⟨kFun, pFun, hfm, hrep⟩, hchoice, hpsum,
    hcm, ⟨N, hNo, hγN, hNΓ, hpos, hkenv, hpenv, ⟨p, hp, hWenv⟩⟩, hH⟩ := hA3
  obtain ⟨Dσ, hDσ⟩ := id hpenv
  obtain ⟨DW, hDW⟩ := id hWenv
  have hrep' : ∀ i g w, E.probability i g w = pFun g (E.obsState i w) :=
    fun i g w => (hrep i g w).2
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense (Vec dγ)
  haveI : Countable ↥(Q ∩ N) := (hQc.mono inter_subset_left).to_subtype
  refine ⟨⟨⟨pFun, N, fun i w => abs (DW i w), fun i w => abs (Dσ i w), hrep',
    fun g hg => (hfm g (hNΓ hg)).2, hNo, hγN, ?_, ?_, ?_,
    fun i => (hmeas i).1.prodMk (hmeas i).2, hind, fun i => (hid i).symm, hcm,
    fun i => (hmeas i).1, fun i => (hmeas i).2, hH⟩, kFun, fun g hg => (hfm g (hNΓ hg)).1,
    fun i g w => (hrep i g w).1, hkenv, hpenv, p, hp, hWenv, hd, hJ⟩⟩
  · intro i
    have h5 : ∀ᵐ w ∂μ, ∀ q : ↥(Q ∩ N), ∑ k, E.probability i q w k = 1 :=
      ae_all_iff.2 fun q => hpsum i q (hNΓ q.2.2)
    filter_upwards [(hDσ i).2, (hDW i).2, hchoice i, hpos i E.γ0 hγN, h5] with w h1 h2 h3 h4 h5
    set y := E.obsState i w
    have hf : (fun g => E.probability i g w) = fun g => pFun g y := funext fun g => hrep' i g w
    have hcp : ContDiffOn ℝ 2 (fun g => pFun g y) N := by rw [← hf]; exact h1.2.1
    have hWfun : ∀ a j, (fun g => Wf pFun g y a j) =
        fun g => weightedChoiceJacobian E i w g (finProdFinEquiv (a, j)) := by
      intro a j; funext g
      rw [wcj_eq E pFun hrep', Equiv.symm_apply_apply]
    have hWd : ∀ g ∈ N, DifferentiableAt ℝ (weightedChoiceJacobian E i w) g := fun g hg =>
      (h2.2.1.contDiffAt (hNo.mem_nhds hg)).differentiableAt (by norm_num)
    refine ⟨hcp, fun a j => ?_, ?_, ?_, fun k => (h3.1 k), h3.2, ?_, ?_, ?_, ?_⟩
    · rw [hWfun a j]
      exact contDiffOn_pi.1 h2.2.1 _
    · refine eqOn_of_dense hNo hQd ?_ 1 fun q hq => ?_
      · exact continuousOn_finset_sum _ fun k _ =>
          (contDiffOn_pi.1 hcp k).continuousOn
      · have := h5 ⟨q, hq⟩
        simpa [hrep'] using this
    · intro k; have := h4 k; rwa [hrep'] at this
    · intro g hg
      have := (h1.2.2 g hg).1
      simp only [hrep'] at this
      exact this.trans (le_abs_self _)
    · intro g hg
      have := (h1.2.2 g hg).2.1
      simp only [hrep'] at this
      exact this.trans (le_abs_self _)
    · intro g hg a j
      have := (h2.2.2 g hg).1
      have h0 := norm_le_pi_norm (weightedChoiceJacobian E i w g) (finProdFinEquiv (a, j))
      rw [Real.norm_eq_abs] at h0
      have e : weightedChoiceJacobian E i w g (finProdFinEquiv (a, j)) = Wf pFun g y a j := by
        rw [wcj_eq E pFun hrep', Equiv.symm_apply_apply]
      rw [e] at h0
      exact h0.trans (this.trans (le_abs_self _))
    · intro g hg a j b
      rw [hWfun a j, fderiv_pi_apply _ g (hWd g hg)]
      exact (abs_apply_le_opNorm _ b _).trans (((h2.2.2 g hg).2).trans (le_abs_self _))
  · have h := memLp_abs_of_rpow (DW 0) (by linarith) (hDW 0).1
    refine h.mono_exponent ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal hp.le
  · have h := memLp_abs_of_rpow (Dσ 0) (by norm_num) (hDσ 0).1
    simpa using h
end UnstructuredDemand.C2E
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace UnstructuredDemand.C2E
open UnstructuredDemand.P7 UnstructuredDemand.P2K
section Gen
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
/-- Chebyshev: normalized sums of centered pairwise-independent `L²` variables with common
variance are bounded in probability. -/
lemma bp_mean [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (hY2 : ∀ i, MemLp (Y i) 2 μ)
    (hYm : ∀ i, ∫ w, Y i w ∂μ = 0) (hindY : ∀ i k, i ≠ k → IndepFun (Y i) (Y k) μ)
    (v : ℝ) (hvar : ∀ i, Var[Y i; μ] = v) :
    BP μ (fun n w => Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i w)) := by
  set S : ℕ → Ω → ℝ := fun n w => ∑ i ∈ Finset.range n, Y i w with hS
  have hS2 : ∀ n, MemLp (S n) 2 μ := fun n => by
    have := memLp_finsetSum' (Finset.range n) (fun i _ => hY2 i)
    convert this using 1
    ext w; simp [hS]
  have hSmean : ∀ n, ∫ w, S n w ∂μ = 0 := fun n => by
    simp only [hS]
    rw [integral_finsetSum _ (fun i _ => (hY2 i).integrable one_le_two)]
    simp [hYm]
  have hSvar : ∀ n, Var[S n; μ] = n * v := fun n => by
    have h1 : Var[∑ i ∈ Finset.range n, Y i; μ] = ∑ i ∈ Finset.range n, Var[Y i; μ] :=
      IndepFun.variance_sum (fun i _ => hY2 i) (fun i _ k _ hik => hindY i k hik)
    have h2 : S n = ∑ i ∈ Finset.range n, Y i := by ext w; simp [hS]
    rw [h2, h1, Finset.sum_congr rfl fun i _ => hvar i]
    simp
  have hv0 : 0 ≤ v := by rw [← hvar 0]; exact variance_nonneg _ _
  intro η hη
  refine ⟨Real.sqrt (v / η) + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  set K := Real.sqrt (v / η) + 1
  have hK : 0 < K := by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hcheb := meas_ge_le_variance_div_sq (hS2 n) (c := K * Real.sqrt n) (by positivity)
  rw [hSvar n, hSmean n] at hcheb
  have hval : (n : ℝ) * v / (K * Real.sqrt n) ^ 2 = v / K ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hn'.le]; field_simp
  rw [hval] at hcheb
  refine le_trans (measure_mono fun w hw => ?_) (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
  · simp only [Set.mem_setOf_eq] at hw ⊢
    rw [sub_zero]
    have he : Real.sqrt n * ((n : ℝ)⁻¹ * S n w) = S n w / Real.sqrt n := by
      rw [eq_div_iff hsq.ne']
      calc Real.sqrt n * ((n : ℝ)⁻¹ * S n w) * Real.sqrt n
          = (Real.sqrt n * Real.sqrt n) * (n : ℝ)⁻¹ * S n w := by ring
        _ = S n w := by rw [Real.mul_self_sqrt hn'.le, mul_inv_cancel₀ hn'.ne', one_mul]
    have hw' : K ≤ |Real.sqrt n * ((n : ℝ)⁻¹ * S n w)| := hw
    rw [he, abs_div, abs_of_pos hsq, le_div_iff₀ hsq] at hw'
    exact hw'
  · rw [div_le_iff₀ (by positivity)]
    have h1 : v / η ≤ K ^ 2 := by
      have := Real.sq_sqrt (show 0 ≤ v / η by positivity)
      nlinarith [Real.sqrt_nonneg (v / η)]
    rw [div_le_iff₀ hη] at h1
    linarith
lemma BP.congr_ae' {Y Z : ℕ → Ω → ℝ} (hY : BP μ Y) (h : ∀ᵐ w ∂μ, ∀ n, Y n w = Z n w) :
    BP μ Z := by
  intro η hη
  obtain ⟨K, hK, hev⟩ := hY η hη
  refine ⟨K, hK, ?_⟩
  filter_upwards [hev] with n hn
  have h0 : μ {w | ¬ ∀ n, Y n w = Z n w} = 0 := ae_iff.1 h
  calc μ {w | K ≤ |Z n w|} ≤ μ ({w | K ≤ |Y n w|} ∪ {w | ¬ ∀ n, Y n w = Z n w}) := by
        refine measure_mono fun w hw => ?_
        by_cases hw2 : ∀ n, Y n w = Z n w
        · left; simp only [Set.mem_setOf_eq] at hw ⊢; rwa [hw2 n]
        · right; exact hw2
    _ ≤ μ {w | K ≤ |Y n w|} + μ {w | ¬ ∀ n, Y n w = Z n w} := measure_union_le _ _
    _ ≤ ENNReal.ofReal η := by rw [h0, add_zero]; exact hn
lemma BP.of_wp1 {Y : ℕ → Ω → ℝ} (K : ℝ) (h : WithProbabilityOne μ (fun n w => |Y n w| < K)) :
    BP μ Y := by
  intro η hη
  refine ⟨max K 1, by positivity, ?_⟩
  filter_upwards [wp1_le_of_wp1 h hη] with n hn
  refine le_trans (measure_mono fun w hw => ?_) hn
  simp only [Set.mem_setOf_eq, not_lt] at hw ⊢
  exact (le_max_left _ _).trans hw
lemma TP.of_convP {d : ℕ} {Y : ℕ → Ω → Vec d} {y0 : Vec d} (h : ConvP μ Y y0) (a : Fin d) :
    TP μ (fun n w => Y n w a - y0 a) := by
  rw [TP_iff_wp1]
  intro ε hε
  refine wp1_mono (fun n w hw => ?_) (h.norm_lt ε hε)
  have := norm_le_pi_norm (Y n w - y0) a
  rw [Real.norm_eq_abs, Pi.sub_apply] at this
  exact this.trans_lt hw
lemma BP.of_convP {d : ℕ} {Y : ℕ → Ω → Vec d} {y0 : Vec d} (h : ConvP μ Y y0) :
    BP μ (fun n w => ∑ a, |Y n w a|) := by
  refine BP.of_wp1 (∑ a, (|y0 a| + 1) + 1) (wp1_mono (fun n w hw => ?_) (h.norm_lt 1 one_pos))
  have h1 : ∀ a, |Y n w a| ≤ |y0 a| + 1 := fun a => by
    have := norm_le_pi_norm (Y n w - y0) a
    rw [Real.norm_eq_abs, Pi.sub_apply] at this
    have h2 := abs_sub_abs_le_abs_sub (Y n w a) (y0 a)
    linarith
  rw [abs_of_nonneg (Finset.sum_nonneg fun a _ => abs_nonneg _)]
  have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h1 a
  linarith
end Gen
variable {Ω : Type*} [MeasurableSpace Ω] {dγ J dθ de dObs : ℕ}
variable (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) [IsProbabilityMeasure μ]
lemma kfam (X : XPack E μ) : ∃ D : ℕ → Ω → ℝ, IIDFam μ (fun i w => (E.obsState i w, E.choice i w))
    X.N E.γ0 (fun g x => fun _ : Fin 1 => X.kFun g x.1) D := by
  obtain ⟨Dk, hDk⟩ := X.hkenv
  refine ⟨fun i w => |Dk i w|, ⟨X.hξm, X.hind, X.hid, X.hNo, X.hγ0, fun g hg =>
    measurable_pi_lambda _ fun _ => (X.hkm g hg).comp measurable_fst, fun i => ?_, ?_⟩⟩
  · filter_upwards [(hDk i).2] with w h
    have hf : (fun g => fun _ : Fin 1 => X.kFun g (E.obsState i w, E.choice i w).1) =
        (fun g => fun _ : Fin 1 => E.counterfactual i g w) := by
      funext g _; rw [X.hkrep]
    simp only at hf ⊢
    rw [hf]
    refine ⟨h.2.1, fun g hg => ⟨by rw [← X.hkrep i g w]; exact (h.2.2 g hg).1.trans (le_abs_self _),
      (h.2.2 g hg).2.1.trans (le_abs_self _), (h.2.2 g hg).2.2.trans (le_abs_self _)⟩⟩
  · have h := memLp_abs_of_rpow (Dk 0) (by norm_num) (hDk 0).1
    simpa using h
end UnstructuredDemand.C2E
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace UnstructuredDemand.C2E
open UnstructuredDemand.P7 UnstructuredDemand.P2K
lemma BP.of_convP_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {Y : ℕ → Ω → Vec d} {y0 : Vec d} (h : ConvP μ Y y0) (a : Fin d) :
    BP μ (fun n w => Y n w a) := by
  refine BP.of_wp1 (|y0 a| + 1) (wp1_mono (fun n w hw => ?_) (h.norm_lt 1 one_pos))
  have := norm_le_pi_norm (Y n w - y0) a
  rw [Real.norm_eq_abs, Pi.sub_apply] at this
  have h2 := abs_sub_abs_le_abs_sub (Y n w a) (y0 a)
  linarith
variable {Ω : Type*} [MeasurableSpace Ω] {dγ J dθ de dObs : ℕ}
variable (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) [IsProbabilityMeasure μ]
theorem khat_conv (X : XPack E μ)
    (hγ : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => ‖E.γHat n w - E.γ0‖ < δ)) :
    ConvP μ (fun n w => case2KGradHat E n w) (case2KGradientMean E μ) := by
  obtain ⟨D, P⟩ := kfam E μ X
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 X.hNo E.γ0 X.hγ0
  have hdq : ∀ x : Vec dObs × Vec (J + 1),
      ContDiffOn ℝ 2 (fun g => fun _ : Fin 1 => X.kFun g x.1) X.N → ∀ g ∈ X.N, ∀ l,
      dq X.N (fun g x => X.kFun g x.1) g l x = fderiv ℝ (fun g => X.kFun g x.1) g (Pi.single l 1) :=
    fun x hx g hg l => by
      have h := dq_first (X := Vec dObs × Vec (J + 1)) (d := dγ) (q := 1) X.N X.hNo
        (fun g x => fun _ : Fin 1 => X.kFun g x.1) x hx 0 g hg l
      exact h
  have hmean : ∀ l, case2KGradientMean E μ l =
      ∫ w, dq X.N (fun g x => X.kFun g x.1) E.γ0 l (E.obsState 0 w, E.choice 0 w) ∂μ := by
    intro l
    unfold case2KGradientMean gradient
    refine integral_congr_ae ?_
    filter_upwards [P.good 0] with w hw
    have hf : (fun g => E.counterfactual 0 g w) = fun g => X.kFun g (E.obsState 0 w) :=
      funext fun g => X.hkrep 0 g w
    rw [hf, hdq _ hw.1 E.γ0 X.hγ0 l]
  refine convP_of_norm fun ε hε => ?_
  have hT : ∀ l, WithProbabilityOne μ (fun n w => |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      dq X.N (fun g x => X.kFun g x.1) (E.γHat n w) l (E.obsState i w, E.choice i w) -
      ∫ w, dq X.N (fun g x => X.kFun g x.1) E.γ0 l (E.obsState 0 w, E.choice 0 w) ∂μ| < ε / 2) :=
    fun l => (TP_iff_wp1.1 (P.partial_dq 0 l E.γHat hγ)) (ε / 2) (by positivity)
  refine wp1_mono (fun n w hw => ?_)
    (wp1_and (wp1_forall _ hT) (wp1_and (hγ ρ hρ) (wp1_ae P.goodAll)))
  obtain ⟨h1, h2, h3⟩ := hw
  have hgN : E.γHat n w ∈ X.N := hball (mem_ball_iff_norm.2 h2)
  refine (pi_norm_lt_iff hε).2 fun l => ?_
  have hk : case2KGradHat E n w l = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      dq X.N (fun g x => X.kFun g x.1) (E.γHat n w) l (E.obsState i w, E.choice i w) := by
    unfold case2KGradHat
    rw [vecMean_range (fun i => gradient (fun g => E.counterfactual i g w) (E.γHat n w))]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hf : (fun g => E.counterfactual i g w) = fun g => X.kFun g (E.obsState i w) :=
      funext fun g => X.hkrep i g w
    unfold gradient
    rw [hf, hdq _ (h3 i).1 _ hgN l]
  rw [Real.norm_eq_abs, Pi.sub_apply, hk, hmean l]
  linarith [h1 l]
theorem HHat_conv (hA3 : Case2Assumption3 E μ)
    (hγ : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => ‖E.γHat n w - E.γ0‖ < δ)) :
    ConvP μ (fun n w => case2HHat E n w) (case2H E μ) := by
  have h1 : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0) (fun _ ↦ 1) :=
    (stochLittleO_one_iff _).2 hγ
  have h2 := case2HHat_consistent dγ J dθ de dObs E μ hA3 h1
  exact convP_mat fun a b ε hε => by
    have := (stochLittleO_one_iff (μ := μ) _).1 (h2 a b) ε hε
    simpa [Real.norm_eq_abs, Matrix.sub_apply] using this
theorem ahat_conv (X : XPack E μ) (hA3 : Case2Assumption3 E μ)
    (hγ : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => ‖E.γHat n w - E.γ0‖ < δ)) :
    ConvP μ (fun n w => (case2HHat E n w)⁻¹.mulVec (case2KGradHat E n w))
      ((case2H E μ)⁻¹.mulVec (case2KGradientMean E μ)) := by
  have hdet : (case2H E μ).det ≠ 0 := ((posDef_iff _).1 X.hH).det_pos.ne'
  have hi : ContinuousAt (fun M : Mat dγ dγ => M⁻¹) (case2H E μ) :=
    continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)
  have h1 := ((HHat_conv E μ hA3 hγ).comp _ hi).prod (khat_conv E μ X hγ)
  exact h1.comp (fun q : Mat dγ dγ × Vec dγ => q.1.mulVec q.2)
    (continuous_fst.matrix_mulVec continuous_snd).continuousAt
theorem det_wp1 (X : XPack E μ) (hA3 : Case2Assumption3 E μ)
    (hγ : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => ‖E.γHat n w - E.γ0‖ < δ)) :
    WithProbabilityOne μ (fun n w => (case2HHat E n w).det ≠ 0) := by
  have hdet : (case2H E μ).det ≠ 0 := ((posDef_iff _).1 X.hH).det_pos.ne'
  exact (HHat_conv E μ hA3 hγ).eventually
    ((Continuous.matrix_det continuous_id).continuousAt.eventually_ne hdet)
theorem lead_bp (X : XPack E μ) (a : Fin dγ) :
    BP μ (fun n w => case2LeadingScore E n w a) := by
  set Y : ℕ → Ω → ℝ := fun i w => sSur X.N X.pFun E.γ0 (E.obsState i w, E.choice i w) a with hY
  have hm := meas_sSur X.N X.pFun X.hpm E.γ0 X.hγ0 a
  have hB := bp_mean Y (fun i => Y_memLp E μ X.toA3Pack i a)
    (fun i => Y_mean_zero E μ X.toA3Pack i a)
    (fun i k hik => (X.hind.comp (fun _ x => sSur X.N X.pFun E.γ0 x a) (fun _ => hm)).indepFun hik)
    (Var[Y 0; μ]) (fun i => ((X.hid i).comp hm).variance_eq)
  refine BP.congr_ae' hB ?_
  filter_upwards [ae_all_iff.2 X.good] with w hw n
  rw [Lead_eq E X.pFun X.hrep, Pi.smul_apply, smul_eq_mul,
    vecMean_range (fun i => sTil X.pFun E.γ0 (E.obsState i w, E.choice i w))]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hY]
  rw [sSur_eq X.N X.hNo X.pFun _ ((hw i).diffp X.hNo) E.γ0 X.hγ0]
end UnstructuredDemand.C2E
open Filter Topology Set Finset
namespace UnstructuredDemand.C2E
variable {d J : ℕ}
lemma dot_cform (M : Mat J J) (hM : M.transpose = M) (A : Mat J d) (B : Mat d d) (k : Vec d)
    (v : Vec J) :
    dotProduct (Matrix.mulVec (M⁻¹ * A * B) k) v =
      dotProduct (Matrix.mulVec B k) (Matrix.mulVec (A.transpose * M⁻¹) v) := by
  have hMi : (M⁻¹).transpose = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hM]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose, hMi, dotProduct_comm]
lemma per_i (ah a : Vec d) (W1 W0 : Mat d J) (Jc : Mat J d) (c s1 s0 : Vec J) (e : Vec d) :
    dotProduct ah ((W1 - W0).mulVec (c - s0)) + dotProduct (ah - a) (W0.mulVec (c - s0)) -
      dotProduct ah (W1.mulVec (s1 - s0 - Jc.mulVec e)) =
    dotProduct ah (W1.mulVec (c - s1)) - dotProduct a (W0.mulVec (c - s0)) +
      dotProduct ah (W1.mulVec (Jc.mulVec e)) := by
  simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
  ring
lemma real_id (sn A B C Q Z κ0 n : ℝ) (hsn : 0 < sn) (hn : n = sn ^ 2) :
    sn * (n⁻¹ * (A + B) - κ0) - sn⁻¹ * (C - n * κ0 + Q) =
      sn * (n⁻¹ * A - n⁻¹ * C - Z) + sn⁻¹ * (B - Q + n * Z) := by
  subst hn; field_simp; ring
lemma global_id (n : ℕ) (hn : 0 < n) (k1 k0 : ℕ → ℝ) (κ0 : ℝ) (ah a khat e : Vec d)
    (W1 W0 : ℕ → Mat d J) (Jc : ℕ → Mat J d) (c s1 s0 : ℕ → Vec J)
    (hkey : ∑ i ∈ range n, dotProduct ah ((W1 i).mulVec ((Jc i).mulVec e)) =
      n * dotProduct khat e) :
    Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i ∈ range n,
        (k1 i + dotProduct ah ((W1 i).mulVec (c i - s1 i))) - κ0) -
      (Real.sqrt n)⁻¹ * ∑ i ∈ range n, (k0 i - κ0 + dotProduct a ((W0 i).mulVec (c i - s0 i))) =
    Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i ∈ range n, k1 i - (n : ℝ)⁻¹ * ∑ i ∈ range n, k0 i -
        dotProduct khat e) +
      (Real.sqrt n)⁻¹ * ∑ i ∈ range n, dotProduct ah ((W1 i - W0 i).mulVec (c i - s0 i)) +
      (Real.sqrt n)⁻¹ * ∑ i ∈ range n, dotProduct (ah - a) ((W0 i).mulVec (c i - s0 i)) -
      (Real.sqrt n)⁻¹ * ∑ i ∈ range n,
        dotProduct ah ((W1 i).mulVec (s1 i - s0 i - (Jc i).mulVec e)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hsq : (n : ℝ) = Real.sqrt n ^ 2 := (Real.sq_sqrt hn'.le).symm
  have hsum : ∑ i ∈ range n, dotProduct ah ((W1 i - W0 i).mulVec (c i - s0 i)) +
      ∑ i ∈ range n, dotProduct (ah - a) ((W0 i).mulVec (c i - s0 i)) -
      ∑ i ∈ range n, dotProduct ah ((W1 i).mulVec (s1 i - s0 i - (Jc i).mulVec e)) =
      ∑ i ∈ range n, dotProduct ah ((W1 i).mulVec (c i - s1 i)) -
        ∑ i ∈ range n, dotProduct a ((W0 i).mulVec (c i - s0 i)) + n * dotProduct khat e := by
    rw [← hkey, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => per_i _ _ _ _ _ _ _ _ _
  have h1 : ∑ i ∈ range n, (k1 i + dotProduct ah ((W1 i).mulVec (c i - s1 i))) =
      ∑ i ∈ range n, k1 i + ∑ i ∈ range n, dotProduct ah ((W1 i).mulVec (c i - s1 i)) :=
    sum_add_distrib
  have h2 : ∑ i ∈ range n, (k0 i - κ0 + dotProduct a ((W0 i).mulVec (c i - s0 i))) =
      ∑ i ∈ range n, k0 i - n * κ0 + ∑ i ∈ range n, dotProduct a ((W0 i).mulVec (c i - s0 i)) := by
    rw [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [h1, h2, real_id _ _ _ _ _ (dotProduct khat e) _ _ hsn hsq, ← hsum]
  ring
lemma dot_split (s : ℝ) (n : ℕ) (ah : Vec d) (v : ℕ → Vec d) :
    s * ∑ i ∈ range n, dotProduct ah (v i) = ∑ a, ah a * (s * ∑ i ∈ range n, v i a) := by
  simp only [dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring
lemma abs_dot_mulVec_le (ah : Vec d) (W : Mat d J) (ρ : Vec J) :
    |dotProduct ah (W.mulVec ρ)| ≤
      (∑ a, |ah a|) * ((∑ a, ∑ j, |W a j|) * ∑ j, |ρ j|) := by
  have hS : 0 ≤ ∑ j, |ρ j| := sum_nonneg fun j _ => abs_nonneg _
  have hrow : ∀ a, |W.mulVec ρ a| ≤ (∑ a, ∑ j, |W a j|) * ∑ j, |ρ j| := by
    intro a
    calc |W.mulVec ρ a| = |∑ j, W a j * ρ j| := rfl
      _ ≤ ∑ j, |W a j * ρ j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |W a j| * ∑ j, |ρ j| := by
          refine sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (single_le_sum (f := fun j => |ρ j|) (fun j _ => abs_nonneg _) (mem_univ j))
            (abs_nonneg _)
      _ = (∑ j, |W a j|) * ∑ j, |ρ j| := by rw [sum_mul]
      _ ≤ (∑ a, ∑ j, |W a j|) * ∑ j, |ρ j| := by
          refine mul_le_mul_of_nonneg_right ?_ hS
          exact single_le_sum (f := fun a => ∑ j, |W a j|)
            (fun a _ => sum_nonneg fun j _ => abs_nonneg _) (mem_univ a)
  calc |dotProduct ah (W.mulVec ρ)| = |∑ a, ah a * W.mulVec ρ a| := rfl
    _ ≤ ∑ a, |ah a * W.mulVec ρ a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, |ah a| * ((∑ a, ∑ j, |W a j|) * ∑ j, |ρ j|) := by
        refine sum_le_sum fun a _ => ?_
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hrow a) (abs_nonneg _)
    _ = _ := by rw [← sum_mul]
end UnstructuredDemand.C2E
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace UnstructuredDemand.C2E
open UnstructuredDemand.P7 UnstructuredDemand.P2K
/-- Markov: averages of a nonnegative integrable i.i.d. sequence are bounded in probability. -/
lemma bp_nonneg_mean {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ξ : ℕ → Ω → X) (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ)
    (φ : X → ℝ) (hφm : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hφi : Integrable (fun w => φ (ξ 0 w)) μ) :
    BP μ (fun n w => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, φ (ξ i w)) := by
  set m := ∫ w, φ (ξ 0 w) ∂μ with hmdef
  have hm0 : 0 ≤ m := integral_nonneg fun w => hφ0 _
  intro η hη
  refine ⟨m / η + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set K := m / η + 1 with hKdef
  have hK : 0 < K := by positivity
  have hi : ∀ i, Integrable (fun w => φ (ξ i w)) μ := fun i =>
    ((hid i).comp hφm).integrable_iff.2 hφi
  have hI : ∀ i, ∫ w, φ (ξ i w) ∂μ = m := fun i => ((hid i).comp hφm).integral_eq
  set Z : Ω → ℝ := fun w => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, φ (ξ i w) with hZ
  have hZ0 : ∀ w, 0 ≤ Z w := fun w =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hφ0 _)
  have hZi : Integrable Z μ := (integrable_finset_sum _ fun i _ => hi i).const_mul _
  have hZint : ∫ w, Z w ∂μ = m := by
    simp only [hZ]
    rw [integral_const_mul, integral_finset_sum _ fun i _ => hi i,
      Finset.sum_congr rfl fun i _ => hI i, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul]
  have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hZ0) hZi K
  have hset : {w | K ≤ |Z w|} = {w | K ≤ Z w} := by
    ext w; simp [abs_of_nonneg (hZ0 w)]
  show μ {w | K ≤ |Z w|} ≤ _
  rw [hset, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hZint] at hmk
  have h1 : μ.real {w | K ≤ Z w} ≤ m / K := by rw [le_div_iff₀ hK]; linarith
  refine h1.trans ?_
  rw [div_le_iff₀ hK, hKdef, mul_add, mul_div_cancel₀ _ hη.ne']
  linarith
/-- Second-order Taylor bound for the inside probabilities. -/
lemma rho_bound {d J dObs : ℕ} (pFun : Vec d → Vec dObs → Vec (J + 1)) (N B : Set (Vec d))
    (hN : IsOpen N) (hBo : IsOpen B) (hBc : Convex ℝ B) (hBN : B ⊆ N) (y : Vec dObs)
    (hcp : ContDiffOn ℝ 2 (fun g => pFun g y) N) {L : ℝ} (hL : 0 ≤ L)
    (hH : ∀ g ∈ B, ∀ (j : Fin J) l m, |fderiv ℝ (fun g => fderiv ℝ (fun g => pFun g y j.castSucc) g
      (Pi.single l 1)) g (Pi.single m 1)| ≤ L)
    {g0 g1 : Vec d} (hg0 : g0 ∈ B) (hg1 : g1 ∈ B) (j : Fin J) :
    |(sIn (pFun g1 y) - sIn (pFun g0 y) - (Jf pFun g1 y).mulVec (g1 - g0)) j| ≤
      d * (d * L) * ‖g1 - g0‖ ^ 2 := by
  set F : Vec d → ℝ := fun g => pFun g y j.castSucc with hF
  have hd : ∀ g ∈ N, DifferentiableAt ℝ (fun g => pFun g y) g := fun g hg =>
    (hcp.contDiffAt (hN.mem_nhds hg)).differentiableAt (by norm_num)
  have hFd : ∀ g ∈ B, DifferentiableAt ℝ F g := fun g hg =>
    (differentiableAt_pi.1 (hd g (hBN hg))) j.castSucc
  have hF2 : ∀ l, ∀ g ∈ B, DifferentiableAt ℝ (fun g => fderiv ℝ F g (Pi.single l 1)) g :=
    fun l g hg => (second_partial (fun g => pFun g y) N hN hcp g (hBN hg) j.castSucc l l).1
  have ht := taylor2 F B hBo hBc hFd hF2 hL (fun g hg l m => hH g hg j l m) hg1 hg0
  have hJ : ∀ l, Jf pFun g1 y j l = fderiv ℝ F g1 (Pi.single l 1) := fun l => by
    have h1 := jacobian_sIn (fun g => pFun g y) g1 (hd g1 (hBN hg1)) j l
    have h2 := fderiv_component (fun g => pFun g y) g1 (hd g1 (hBN hg1)) j.castSucc
      (Pi.single l 1)
    beta_reduce at h1 h2
    rw [Jf, h1, ← h2]
  have hexpr : (sIn (pFun g1 y) - sIn (pFun g0 y) - (Jf pFun g1 y).mulVec (g1 - g0)) j =
      -(F g0 - F g1 - ∑ l, (g0 l - g1 l) * fderiv ℝ F g1 (Pi.single l 1)) := by
    have hs : ∑ l, (g0 l - g1 l) * fderiv ℝ F g1 (Pi.single l 1) =
        -∑ l, Jf pFun g1 y j l * (g1 - g0) l := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [hJ l, Pi.sub_apply]; ring
    rw [hs]
    simp only [Pi.sub_apply, sIn, Matrix.mulVec, dotProduct, hF]
    ring
  rw [hexpr, abs_neg, norm_sub_rev g1 g0]
  exact ht
variable {Ω : Type*} [MeasurableSpace Ω] {dγ J dθ de dObs : ℕ}
variable (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) [IsProbabilityMeasure μ]
/-- Term T4: the second-order remainder of the inside probabilities. -/
theorem rem_term (X : XPack E μ) (hA3 : Case2Assumption3 E μ)
    (hγ : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0) (inversePowerRate (1 / 4))) :
    TP μ (fun n w => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
      dotProduct ((case2HHat E n w)⁻¹.mulVec (case2KGradHat E n w))
        (((insideJacobian E i (E.γHat n w) w).transpose *
            (choiceCovariance E i (E.γHat n w) w)⁻¹).mulVec
          (insideProbability E i (E.γHat n w) w - insideProbability E i E.γ0 w -
            (insideJacobian E i (E.γHat n w) w).mulVec (E.γHat n w - E.γ0)))) := by
  obtain ⟨hγδ, hγ2⟩ := rate_facts _ _ hγ
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 X.hNo E.γ0 X.hγ0
  set B := Metric.ball E.γ0 ρ with hBdef
  have hBN : B ⊆ X.N := hball
  set F1 : Vec dγ → Vec dObs → ℝ := fun g y => ∑ a, ∑ j, |Wsur X.N X.pFun g y a j| with hF1
  set F2 : Vec dγ → Vec dObs → ℝ := fun g y => ∑ j : Fin J, ∑ l, ∑ m,
    |dq X.N (fun g' y => dq X.N (fun g y => X.pFun g y j.castSucc) g' l y) g m y| with hF2
  have hF1m : ∀ g ∈ B, Measurable (F1 g) := fun g hg =>
    Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun j _ =>
      (meas_Wsur X.N X.pFun X.hpm g (hball hg) a j).abs
  have hF2m : ∀ g ∈ B, Measurable (F2 g) := fun g hg =>
    Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun l _ =>
      Finset.measurable_sum _ fun m _ =>
        (measurable_dq X.N _ (fun g' hg' => measurable_dq X.N _
          (fun g hg => meas_p X.N X.pFun X.hpm g hg _) g' hg' l) g (hball hg) m).abs
  obtain ⟨S1, hS1m, hS10, hS1⟩ := supEnv B Metric.isOpen_ball F1 hF1m
  obtain ⟨S2, hS2m, hS20, hS2⟩ := supEnv B Metric.isOpen_ball F2 hF2m
  obtain ⟨Dσ2, hDσ2⟩ := X.hpenv
  have hgi : ∀ i, ∀ᵐ w ∂μ,
      GoodObs X.N E.γ0 X.pFun (E.obsState i w, E.choice i w) (X.DW i w) (X.Dσ i w) ∧
      0 ≤ Dσ2 i w ∧ ContDiffOn ℝ 2 (fun g => X.pFun g (E.obsState i w)) X.N ∧
      ∀ g ∈ X.N, ‖fderiv ℝ (fderiv ℝ (fun g => X.pFun g (E.obsState i w))) g‖ ≤ Dσ2 i w := by
    intro i
    filter_upwards [X.good i, (hDσ2 i).2] with w hw hd
    have hf : (fun g => E.probability i g w) = fun g => X.pFun g (E.obsState i w) :=
      funext fun g => X.hrep i g w
    rw [hf] at hd
    exact ⟨hw, hd.1, hd.2.1, fun g hg => (hd.2.2 g hg).2.2⟩
  have hS1i : ∀ i, ∀ᵐ w ∂μ, S1 (E.obsState i w) ≤ ∑ _a : Fin dγ, ∑ _j : Fin J, X.DW i w ∧
      ∀ g ∈ B, |F1 g (E.obsState i w)| ≤ S1 (E.obsState i w) := by
    intro i
    filter_upwards [hgi i] with w hw
    obtain ⟨hgo, -, -, -⟩ := hw
    set y := E.obsState i w
    have heq : ∀ g ∈ B, F1 g y = ∑ a, ∑ j, |Wf X.pFun g y a j| := fun g hg => by
      simp only [hF1]; rw [Wsur_eq X.N X.hNo X.pFun y (hgo.diffp X.hNo) g (hball hg)]
    have hc : ContinuousOn (fun g => F1 g y) B := by
      refine ContinuousOn.congr (f := fun g => ∑ a, ∑ j, |Wf X.pFun g y a j|) ?_ heq
      exact continuousOn_finset_sum _ fun a _ => continuousOn_finset_sum _ fun j _ =>
        ((hgo.cW a j).continuousOn.mono hBN).abs
    have hDW0 : 0 ≤ X.DW i w :=
      (abs_nonneg _).trans (hgo.bW E.γ0 X.hγ0 ⟨0, X.hd⟩ ⟨0, X.hJ⟩)
    have hD0 : 0 ≤ ∑ _a : Fin dγ, ∑ _j : Fin J, X.DW i w :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hDW0
    have hbd : ∀ g ∈ B, |F1 g y| ≤ ∑ _a : Fin dγ, ∑ _j : Fin J, X.DW i w := fun g hg => by
      rw [heq g hg, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _)]
      exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ => hgo.bW g (hball hg) a j
    exact hS1 y hc _ hD0 hbd
  have hS2i : ∀ i, ∀ᵐ w ∂μ, S2 (E.obsState i w) ≤
      ∑ _j : Fin J, ∑ _l : Fin dγ, ∑ _m : Fin dγ, Dσ2 i w ∧
      ∀ g ∈ B, ∀ (j : Fin J) l m, |fderiv ℝ (fun g => fderiv ℝ
        (fun g => X.pFun g (E.obsState i w) j.castSucc) g (Pi.single l 1)) g (Pi.single m 1)| ≤
        S2 (E.obsState i w) := by
    intro i
    filter_upwards [hgi i] with w hw
    obtain ⟨-, hD0, hcp, hd2⟩ := hw
    set y := E.obsState i w
    have hterm : ∀ g ∈ B, ∀ (j : Fin J) l m,
        |dq X.N (fun g' y => dq X.N (fun g y => X.pFun g y j.castSucc) g' l y) g m y| =
        |fderiv ℝ (fun g => fderiv ℝ (fun g => X.pFun g y j.castSucc) g (Pi.single l 1)) g
          (Pi.single m 1)| := fun g hg j l m => by
      have h := dq_second (X := Vec dObs) (d := dγ) (q := J + 1) X.N X.hNo
        (fun g y => X.pFun g y) y hcp j.castSucc g (hball hg) l m
      exact congrArg abs h
    have heq : ∀ g ∈ B, F2 g y = ∑ j : Fin J, ∑ l, ∑ m, |fderiv ℝ (fun g => fderiv ℝ
        (fun g => X.pFun g y j.castSucc) g (Pi.single l 1)) g (Pi.single m 1)| := fun g hg => by
      simp only [hF2]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun m _ => hterm g hg j l m
    have hc : ContinuousOn (fun g => F2 g y) B := by
      refine ContinuousOn.congr (f := fun g => ∑ j : Fin J, ∑ l, ∑ m, |fderiv ℝ (fun g => fderiv ℝ
        (fun g => X.pFun g y j.castSucc) g (Pi.single l 1)) g (Pi.single m 1)|) ?_ heq
      refine continuousOn_finset_sum _ fun j _ => continuousOn_finset_sum _ fun l _ =>
        continuousOn_finset_sum _ fun m _ => ?_
      have h := contOn_second (fun g => X.pFun g y) X.N X.hNo hcp j.castSucc l m
      exact (h.mono hBN).abs
    have hsec : ∀ g ∈ B, ∀ (j : Fin J) l m, |fderiv ℝ (fun g => fderiv ℝ
        (fun g => X.pFun g y j.castSucc) g (Pi.single l 1)) g (Pi.single m 1)| ≤ Dσ2 i w :=
      fun g hg j l m =>
        (abs_second_le (fun g => X.pFun g y) X.N X.hNo hcp g (hball hg) j.castSucc l m).trans
          (hd2 g (hball hg))
    have hDD : 0 ≤ ∑ _j : Fin J, ∑ _l : Fin dγ, ∑ _m : Fin dγ, Dσ2 i w :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hD0
    have hbd : ∀ g ∈ B, |F2 g y| ≤ ∑ _j : Fin J, ∑ _l : Fin dγ, ∑ _m : Fin dγ, Dσ2 i w :=
      fun g hg => by
        rw [heq g hg, abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => abs_nonneg _)]
        exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
          Finset.sum_le_sum fun m _ => hsec g hg j l m
    obtain ⟨hS, hS'⟩ := hS2 y hc _ hDD hbd
    refine ⟨hS, fun g hg j l m => ?_⟩
    refine le_trans ?_ ((le_abs_self _).trans (hS' g hg))
    rw [heq g hg]
    refine le_trans ?_ (Finset.single_le_sum (f := fun j : Fin J => ∑ l, ∑ m, |fderiv ℝ
      (fun g => fderiv ℝ (fun g => X.pFun g y j.castSucc) g (Pi.single l 1)) g (Pi.single m 1)|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ j))
    refine le_trans ?_ (Finset.single_le_sum (f := fun l : Fin dγ => ∑ m, |fderiv ℝ
      (fun g => fderiv ℝ (fun g => X.pFun g y j.castSucc) g (Pi.single l 1)) g (Pi.single m 1)|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ l))
    exact Finset.single_le_sum (f := fun m : Fin dγ => |fderiv ℝ
      (fun g => fderiv ℝ (fun g => X.pFun g y j.castSucc) g (Pi.single l 1)) g (Pi.single m 1)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ m)
  have hDσL2 : MemLp (fun w => |Dσ2 0 w|) 2 μ := by
    have := memLp_abs_of_rpow (Dσ2 0) (by norm_num) (hDσ2 0).1
    simpa using this
  have hint : Integrable (fun w => S1 (E.obsState 0 w) * S2 (E.obsState 0 w)) μ := by
    refine Integrable.mono' ((integrable_prod_of_memLp X.hDW hDσL2).const_mul
        ((dγ : ℝ) * J * (J * (dγ * dγ))))
      ((hS1m.comp (X.hobs 0)).mul (hS2m.comp (X.hobs 0))).aestronglyMeasurable ?_
    filter_upwards [hS1i 0, hS2i 0, hgi 0] with w h1 h2 h3
    have hDW0 : 0 ≤ X.DW 0 w :=
      (abs_nonneg _).trans (h3.1.bW E.γ0 X.hγ0 ⟨0, X.hd⟩ ⟨0, X.hJ⟩)
    have e1 := h1.1
    have e2 := h2.1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e1 e2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hS10 _) (hS20 _))]
    have hA1 : 0 ≤ (dγ : ℝ) * (J * X.DW 0 w) := by positivity
    calc S1 (E.obsState 0 w) * S2 (E.obsState 0 w)
        ≤ ((dγ : ℝ) * (J * X.DW 0 w)) * (J * (dγ * (dγ * Dσ2 0 w))) :=
          mul_le_mul e1 e2 (hS20 _) hA1
      _ ≤ ((dγ : ℝ) * (J * X.DW 0 w)) * (J * (dγ * (dγ * |Dσ2 0 w|))) := by
          gcongr; exact le_abs_self _
      _ = (dγ : ℝ) * J * (J * (dγ * dγ)) * (X.DW 0 w * |Dσ2 0 w|) := by ring
  have hM : BP μ (fun n w => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      S1 (E.obsState i w) * S2 (E.obsState i w)) :=
    bp_nonneg_mean (fun i w => E.obsState i w) (fun i => obs_identDistrib E μ X.toA3Pack i)
      (fun y => S1 y * S2 y) (hS1m.mul hS2m) (fun y => mul_nonneg (hS10 y) (hS20 y)) hint
  have hA : BP μ (fun n w => ∑ a, |((case2HHat E n w)⁻¹.mulVec (case2KGradHat E n w)) a|) :=
    BP.of_convP (ahat_conv E μ X hA3 hγδ)
  have hY := (hA.mul hM).mul_TP hγ2
  refine hY.of_le_wp1 (C := (J : ℝ) * (dγ * dγ)) (by positivity) ?_
  refine wp1_eventually ?_ (wp1_and (hγδ ρ hρ)
    (wp1_ae (ae_all_iff.2 fun i => (hgi i).and ((hS1i i).and (hS2i i)))))
  filter_upwards [eventually_ge_atTop 1] with n hn w ⟨hr, hgw⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  set γh := E.γHat n w with hγh
  have hγB : γh ∈ B := mem_ball_iff_norm.2 hr
  have hγ0B : E.γ0 ∈ B := Metric.mem_ball_self hρ
  set ah := (case2HHat E n w)⁻¹.mulVec (case2KGradHat E n w) with hah
  set A := ∑ a, |ah a| with hAdef
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set e2 := ‖γh - E.γ0‖ ^ 2 with he2
  have hper : ∀ i, |dotProduct ah (((insideJacobian E i γh w).transpose *
        (choiceCovariance E i γh w)⁻¹).mulVec
        (insideProbability E i γh w - insideProbability E i E.γ0 w -
          (insideJacobian E i γh w).mulVec (γh - E.γ0)))| ≤
      A * (S1 (E.obsState i w) * (J * (dγ * (dγ * S2 (E.obsState i w))) * e2)) := by
    intro i
    obtain ⟨⟨hgo, -, hcp, -⟩, ⟨-, hS1g⟩, ⟨-, hS2g⟩⟩ := hgw i
    set y := E.obsState i w
    have hW : (insideJacobian E i γh w).transpose * (choiceCovariance E i γh w)⁻¹ =
        Wsur X.N X.pFun γh y := by
      rw [insideJacobian_eq E X.pFun X.hrep, choiceCovariance_eq E X.pFun X.hrep,
        Wsur_eq X.N X.hNo X.pFun y (hgo.diffp X.hNo) γh (hball hγB)]
      rfl
    have hρv : insideProbability E i γh w - insideProbability E i E.γ0 w -
        (insideJacobian E i γh w).mulVec (γh - E.γ0) =
        sIn (X.pFun γh y) - sIn (X.pFun E.γ0 y) - (Jf X.pFun γh y).mulVec (γh - E.γ0) := by
      rw [insideProbability_eq E X.pFun X.hrep, insideProbability_eq E X.pFun X.hrep,
        insideJacobian_eq E X.pFun X.hrep]
    rw [hW, hρv]
    refine (abs_dot_mulVec_le _ _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hA0
    have h1 : ∑ a, ∑ j, |Wsur X.N X.pFun γh y a j| ≤ S1 y :=
      (le_abs_self _).trans (hS1g γh hγB)
    have h2 : ∑ j, |(sIn (X.pFun γh y) - sIn (X.pFun E.γ0 y) -
        (Jf X.pFun γh y).mulVec (γh - E.γ0)) j| ≤ J * (dγ * (dγ * S2 y)) * e2 := by
      calc _ ≤ ∑ _j : Fin J, dγ * (dγ * S2 y) * e2 := Finset.sum_le_sum fun j _ =>
            rho_bound X.pFun X.N B X.hNo Metric.isOpen_ball (convex_ball _ _) hBN y hcp
              (hS20 y) hS2g hγ0B hγB j
        _ = J * (dγ * (dγ * S2 y)) * e2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hS10 y)
  have hY0 : 0 ≤ A * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      S1 (E.obsState i w) * S2 (E.obsState i w)) * (Real.sqrt n * e2) := by
    have : 0 ≤ ∑ i ∈ Finset.range n, S1 (E.obsState i w) * S2 (E.obsState i w) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hS10 _) (hS20 _)
    positivity
  rw [abs_of_nonneg hY0]
  have hinv : (Real.sqrt n)⁻¹ = (n : ℝ)⁻¹ * Real.sqrt n := by
    rw [← div_eq_inv_mul, Real.sqrt_div_self]
  calc _ ≤ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
        A * (S1 (E.obsState i w) * (J * (dγ * (dγ * S2 (E.obsState i w))) * e2)) := by
        rw [abs_mul, abs_of_pos (inv_pos.2 hsq)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hsq.le)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hper i)
    _ = (J : ℝ) * (dγ * dγ) * (A * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        S1 (E.obsState i w) * S2 (E.obsState i w)) * (Real.sqrt n * e2)) := by
        rw [hinv]
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
end UnstructuredDemand.C2E
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace UnstructuredDemand.C2E
open UnstructuredDemand.P7 UnstructuredDemand.P2K
variable {Ω : Type*} [MeasurableSpace Ω] {dγ J dθ de dObs : ℕ}
variable (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) [IsProbabilityMeasure μ]
/-- Term T2 of the expansion: the centered weighted-residual empirical process vanishes. -/
theorem ep_term (X : XPack E μ)
    (hγ : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0) (inversePowerRate (1 / 4)))
    (a : Fin dγ) :
    TP μ (fun n w => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, ∑ j : Fin J,
      (Wsur X.N X.pFun (E.γHat n w) (E.obsState i w) a j -
        Wsur X.N X.pFun E.γ0 (E.obsState i w) a j) *
      (E.choice i w j.castSucc - X.pFun E.γ0 (E.obsState i w) j.castSucc)) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 X.hNo E.γ0 X.hγ0
  have hB : ∀ g, ‖g - E.γ0‖ < ρ → g ∈ X.N := fun g hg => hball (mem_ball_iff_norm.2 hg)
  set ξ : ℕ → Ω → Vec dObs × Vec (J + 1) := fun i w => (E.obsState i w, E.choice i w) with hξ
  set V : Vec dγ → Vec dObs → (Fin J → ℝ) := fun g y j => Wsur X.N X.pFun g y a j with hV
  set e : Vec dObs × Vec (J + 1) → Fin J → ℝ :=
    fun x j => x.2 j.castSucc - X.pFun E.γ0 x.1 j.castSucc with he
  have hVm : ∀ g, ‖g - E.γ0‖ < ρ → Measurable (V g) := fun g hg =>
    measurable_pi_lambda _ fun j => meas_Wsur X.N X.pFun X.hpm g (hB g hg) a j
  have hVm' : ∀ g ∈ Metric.ball E.γ0 ρ, Measurable (V g) := fun g hg =>
    hVm g (mem_ball_iff_norm.1 hg)
  have hem : Measurable e := measurable_pi_lambda _ fun j =>
    ((measurable_pi_apply _).comp measurable_snd).sub
      ((meas_p X.N X.pFun X.hpm E.γ0 X.hγ0 _).comp measurable_fst)
  obtain ⟨L, hLm, hL0, hLprop⟩ := lipEnv (Metric.ball E.γ0 ρ) Metric.isOpen_ball V hVm'
  obtain ⟨DWp, hDWp⟩ := X.hWenv
  have hlip : ∀ i, ∀ᵐ w ∂μ, ContinuousOn (fun g => V g (E.obsState i w)) (Metric.ball E.γ0 ρ) ∧
      0 ≤ DWp i w ∧ ∀ g ∈ Metric.ball E.γ0 ρ, ∀ g' ∈ Metric.ball E.γ0 ρ,
        ‖V g (E.obsState i w) - V g' (E.obsState i w)‖ ≤ DWp i w * ‖g - g'‖ := by
    intro i
    filter_upwards [X.good i, (hDWp i).2] with w hw hd
    set y := E.obsState i w
    have hVeq : ∀ g ∈ X.N, V g y = fun j => Wf X.pFun g y a j := fun g hg => by
      funext j; simp only [hV]
      rw [Wsur_eq X.N X.hNo X.pFun y (hw.diffp X.hNo) g hg]
    have hent : ∀ g j, Wf X.pFun g y a j =
        weightedChoiceJacobian E i w g (finProdFinEquiv (a, j)) := fun g j => by
      rw [wcj_eq E X.pFun X.hrep, Equiv.symm_apply_apply]
    refine ⟨?_, hd.1, fun g hg g' hg' => ?_⟩
    · refine ContinuousOn.congr (f := fun g => fun j => Wf X.pFun g y a j) ?_ ?_
      · exact (continuousOn_pi.2 fun j => (hw.cW a j).continuousOn).mono
          (fun g hg => hball hg)
      · intro g hg; exact hVeq g (hball hg)
    · rw [hVeq g (hball hg), hVeq g' (hball hg')]
      have hconv : Convex ℝ (Metric.ball E.γ0 ρ) := convex_ball _ _
      have hdiff : ∀ x ∈ Metric.ball E.γ0 ρ,
          DifferentiableAt ℝ (weightedChoiceJacobian E i w) x := fun x hx =>
        (hd.2.1.contDiffAt (X.hNo.mem_nhds (hball hx))).differentiableAt (by norm_num)
      have hbd : ∀ x ∈ Metric.ball E.γ0 ρ, ‖fderiv ℝ (weightedChoiceJacobian E i w) x‖ ≤ DWp i w :=
        fun x hx => (hd.2.2 x (hball hx)).2
      have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hbd hg' hg
      refine le_trans ?_ hmv
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
      simp only [Pi.sub_apply]
      rw [hent g j, hent g' j]
      have := norm_le_pi_norm (weightedChoiceJacobian E i w g - weightedChoiceJacobian E i w g')
        (finProdFinEquiv (a, j))
      simpa using this
  have hgood : ∀ᵐ ω ∂μ, ∀ i, (∀ j, |e (ξ i ω) j| ≤ 1) ∧ ∀ g g', ‖g - E.γ0‖ < ρ →
      ‖g' - E.γ0‖ < ρ → ‖V g (ξ i ω).1 - V g' (ξ i ω).1‖ ≤ L (ξ i ω).1 * ‖g - g'‖ := by
    filter_upwards [ae_all_iff.2 hlip, ae_all_iff.2 X.good] with w hw hg i
    refine ⟨fun j => (hg i).abs_resid_le X.hγ0 j.castSucc, fun g g' h1 h2 => ?_⟩
    obtain ⟨hc, hD0, hl⟩ := hw i
    exact ((hLprop _ hc _ hD0 hl).2) g (mem_ball_iff_norm.2 h1) g' (mem_ball_iff_norm.2 h2)
  have hLp : Integrable (fun ω => L (ξ 0 ω).1 ^ X.p) μ := by
    refine Integrable.mono' (hDWp 0).1
      ((hLm.comp (measurable_fst.comp (X.hξm 0))).pow_const X.p).aestronglyMeasurable ?_
    filter_upwards [hlip 0] with w hw
    obtain ⟨hc, hD0, hl⟩ := hw
    have h1 := (hLprop _ hc _ hD0 hl).1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hL0 _) _)]
    have h2 : L (ξ 0 w).1 ≤ |DWp 0 w| := h1.trans (le_abs_self _)
    exact Real.rpow_le_rpow (hL0 _) h2 (by linarith [X.hp])
  have hmean : ∀ h : Vec dObs → ℝ, Measurable h → Integrable (fun ω => h (ξ 0 ω).1) μ → ∀ j,
      ∫ ω, h (ξ 0 ω).1 * e (ξ 0 ω) j ∂μ = 0 := by
    intro h hm hi j
    have hint1 : Integrable (fun w => h (E.obsState 0 w) * E.choice 0 w j.castSucc) μ := by
      refine hi.norm.mono' (hi.aestronglyMeasurable.mul
          ((measurable_pi_apply _).comp (X.hch 0)).aestronglyMeasurable) ?_
      filter_upwards [X.good 0] with w hw
      rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      have h := hw.c01 j.castSucc
      simp only at h
      rcases h with h | h <;> simp [h]
    have hint2 : Integrable (fun w => h (E.obsState 0 w) *
        X.pFun E.γ0 (E.obsState 0 w) j.castSucc) μ := by
      refine hi.norm.mono' (hi.aestronglyMeasurable.mul
          (((measurable_pi_apply _).comp (X.hpm _ X.hγ0)).comp (X.hobs 0)).aestronglyMeasurable) ?_
      filter_upwards [X.good 0] with w hw
      rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      obtain ⟨h1, h2⟩ := hw.p0_bounds X.hγ0 j.castSucc
      simp only at h1 h2
      rw [Real.norm_eq_abs, abs_of_pos h1]; exact h2
    have hfun : (fun ω => h (ξ 0 ω).1 * e (ξ 0 ω) j) = fun w =>
        h (E.obsState 0 w) * E.choice 0 w j.castSucc -
          h (E.obsState 0 w) * X.pFun E.γ0 (E.obsState 0 w) j.castSucc := by
      funext w; simp only [hξ, he]; ring
    rw [hfun, integral_sub hint1 hint2, cond_mean E μ X.toA3Pack 0 h hm hi j.castSucc, sub_self]
  exact ep_vanish μ ξ X.hξm X.hind X.hid E.γ0 ρ hρ V hVm e hem L hLm hL0 X.p X.hp hLp hgood
    hmean E.γHat hγ
end UnstructuredDemand.C2E
open Filter Topology Set MeasureTheory Finset
namespace UnstructuredDemand.P7
variable {Ω : Type*} [MeasurableSpace Ω] {dγ J dθ de dObs : ℕ}
lemma outer_transpose {m : ℕ} (p : Vec m) : (outer p p).transpose = outer p p := by
  ext a b; simp [outer, mul_comm]
lemma HHat_isSymm (E : Case2Experiment Ω dγ J dθ de dObs) (n : ℕ) (w : Ω) :
    (case2HHat E n w).IsSymm := by
  unfold Matrix.IsSymm case2HHat matrixMean
  rw [Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hV : (choiceCovariance E i (E.γHat n w) w).transpose = choiceCovariance E i (E.γHat n w) w := by
    unfold choiceCovariance
    rw [Matrix.transpose_sub, Matrix.diagonal_transpose, outer_transpose]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, hV]
  simp only [Matrix.mul_assoc]
lemma quad_GHG {p d : ℕ} (G : Mat p d) (H : Mat d d) (x : Vec p) :
    dotProduct x ((G * H * G.transpose).mulVec x) = quadForm H (G.transpose.mulVec x) := by
  unfold quadForm
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
lemma isUnit_GHG {p d : ℕ} (G : Mat p d) (H : Mat d d) (hH : IsPositiveDefinite H)
    (hG : FullRowRank G) : IsUnit (G * H * G.transpose).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  rw [← sub_eq_zero]
  set z := x - y
  have hz : (G * H * G.transpose).mulVec z = 0 := by
    simp only [z, Matrix.mulVec_sub, hxy, sub_self]
  by_contra hne
  have hGz : G.transpose.mulVec z ≠ 0 := fun h => hne (hG (by rw [h, Matrix.mulVec_zero]))
  have := hH.2 _ hGz
  rw [← quad_GHG, hz, dotProduct_zero] at this
  exact lt_irrefl _ this
/-- `M S Gθ' = 0` for the projection `M = I - S Gθ'(GθHGθ')⁻¹GθS`. -/
lemma proj_kills {p d : ℕ} (G : Mat p d) (H S : Mat d d) (hS : S * S = H)
    (hK : IsUnit (G * H * G.transpose).det) :
    (1 - S * G.transpose * (G * H * G.transpose)⁻¹ * G * S) * S * G.transpose = 0 := by
  have hinv := Matrix.nonsing_inv_mul _ hK
  have : S * G.transpose * (G * H * G.transpose)⁻¹ * G * S * S * G.transpose =
      S * G.transpose * ((G * H * G.transpose)⁻¹ * (G * H * G.transpose)) := by
    rw [← hS]; simp only [Matrix.mul_assoc]
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, this, hinv, Matrix.mul_one, sub_self]
lemma jac_entry_eq {k q : ℕ} (g : Vec k → Vec q) (x : Vec k) (i : Fin q) (v : Vec k)
    (hg : DifferentiableAt ℝ g x) :
    (jacobian g x).mulVec v i = fderiv ℝ g x v i := by
  have hv : v = ∑ b, v b • (Pi.single b 1 : Vec k) := by
    ext c; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  simp [map_sum, Finset.sum_apply, jacobian, Matrix.mulVec, dotProduct, mul_comm]
lemma fderiv_left {k l q : ℕ} (f : Vec k × Vec l → Vec q) (p : Vec k × Vec l)
    (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ (fun th => f (th, p.2)) p.1 = (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ _ _) := by
  have h : HasFDerivAt (fun th => f (th, p.2))
      ((fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ _ _)) p.1 :=
    hf.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)
  exact h.fderiv
lemma fderiv_right' {k l q : ℕ} (f : Vec k × Vec l → Vec q) (p : Vec k × Vec l)
    (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ (fun e => f (p.1, e)) p.2 = (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ _ _) := by
  have h : HasFDerivAt (fun e => f (p.1, e))
      ((fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ _ _)) p.2 :=
    hf.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
  exact h.fderiv
end UnstructuredDemand.P7
namespace UnstructuredDemand.P7
lemma fderiv_left_c {k l q : ℕ} (g : Vec k → Vec l → Vec q) (θ : Vec k) (e : Vec l)
    (hf : DifferentiableAt ℝ (fun p : Vec k × Vec l => g p.1 p.2) (θ, e)) :
    fderiv ℝ (fun th => g th e) θ =
      (fderiv ℝ (fun p : Vec k × Vec l => g p.1 p.2) (θ, e)).comp
        (ContinuousLinearMap.inl ℝ _ _) := by
  have h : HasFDerivAt (fun th => g th e) ((fderiv ℝ (fun p : Vec k × Vec l => g p.1 p.2) (θ, e)).comp
      (ContinuousLinearMap.inl ℝ _ _)) θ := by
    have h1 : HasFDerivAt (fun th : Vec k => (th, e)) (ContinuousLinearMap.inl ℝ (Vec k) (Vec l)) θ :=
      hasFDerivAt_prodMk_left θ e
    exact hf.hasFDerivAt.comp θ h1
  exact h.fderiv
lemma fderiv_right_c {k l q : ℕ} (g : Vec k → Vec l → Vec q) (θ : Vec k) (e : Vec l)
    (hf : DifferentiableAt ℝ (fun p : Vec k × Vec l => g p.1 p.2) (θ, e)) :
    fderiv ℝ (fun e => g θ e) e =
      (fderiv ℝ (fun p : Vec k × Vec l => g p.1 p.2) (θ, e)).comp
        (ContinuousLinearMap.inr ℝ _ _) := by
  have h : HasFDerivAt (fun e => g θ e) ((fderiv ℝ (fun p : Vec k × Vec l => g p.1 p.2) (θ, e)).comp
      (ContinuousLinearMap.inr ℝ _ _)) e := hf.hasFDerivAt.comp e (hasFDerivAt_prodMk_right θ e)
  exact h.fderiv
lemma diff_left_c {k l q : ℕ} (g : Vec k → Vec l → Vec q) (θ : Vec k) (e : Vec l)
    (hf : DifferentiableAt ℝ (fun p : Vec k × Vec l => g p.1 p.2) (θ, e)) :
    DifferentiableAt ℝ (fun th => g th e) θ := by
  have h : HasFDerivAt (fun th => g th e) ((fderiv ℝ (fun p : Vec k × Vec l => g p.1 p.2) (θ, e)).comp
      (ContinuousLinearMap.inl ℝ _ _)) θ := by
    have h1 : HasFDerivAt (fun th : Vec k => (th, e)) (ContinuousLinearMap.inl ℝ (Vec k) (Vec l)) θ :=
      hasFDerivAt_prodMk_left θ e
    exact hf.hasFDerivAt.comp θ h1
  exact h.differentiableAt
lemma diff_right_c {k l q : ℕ} (g : Vec k → Vec l → Vec q) (θ : Vec k) (e : Vec l)
    (hf : DifferentiableAt ℝ (fun p : Vec k × Vec l => g p.1 p.2) (θ, e)) :
    DifferentiableAt ℝ (fun e => g θ e) e := by
  have h : HasFDerivAt (fun e => g θ e) ((fderiv ℝ (fun p : Vec k × Vec l => g p.1 p.2) (θ, e)).comp
      (ContinuousLinearMap.inr ℝ _ _)) e := hf.hasFDerivAt.comp e (hasFDerivAt_prodMk_right θ e)
  exact h.differentiableAt
/-- Entries of the transposed partial Jacobian in `θ`. -/
lemma Gentry {k l q : ℕ} (g : Vec k → Vec l → Vec q) (θ : Vec k) (e : Vec l)
    (hf : DifferentiableAt ℝ (fun p : Vec k × Vec l => g p.1 p.2) (θ, e)) (j : Fin k) (i : Fin q) :
    (jacobian (fun th => g th e) θ).transpose j i =
      fderiv ℝ (fun p : Vec k × Vec l => g p.1 p.2) (θ, e)
        (ContinuousLinearMap.inl ℝ _ _ (Pi.single j 1)) i := by
  simp only [Matrix.transpose_apply, jacobian]
  rw [fderiv_left_c g θ e hf]
  rfl
/-- The derivative of the composite splits into the two partial Jacobians. -/
lemma L_split {k l q : ℕ} (g : Vec k → Vec l → Vec q) (θ : Vec k) (e : Vec l)
    (hf : DifferentiableAt ℝ (fun p : Vec k × Vec l => g p.1 p.2) (θ, e)) (x : Vec k) (y : Vec l) :
    fderiv ℝ (fun p : Vec k × Vec l => g p.1 p.2) (θ, e) (x, y) =
      (jacobian (fun th => g th e) θ).transpose.transpose.mulVec x +
        (jacobian (fun e => g θ e) e).transpose.transpose.mulVec y := by
  rw [Matrix.transpose_transpose, Matrix.transpose_transpose]
  ext i
  rw [Pi.add_apply, jac_entry_eq _ _ i x (diff_left_c g θ e hf),
    jac_entry_eq _ _ i y (diff_right_c g θ e hf), fderiv_left_c g θ e hf,
    fderiv_right_c g θ e hf]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply]
  rw [← Pi.add_apply, ← map_add]
  simp
end UnstructuredDemand.P7
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace UnstructuredDemand.C2E
open UnstructuredDemand.P7 UnstructuredDemand.P2K
variable {Ω : Type*} [MeasurableSpace Ω] {dγ J dθ de dObs : ℕ}
lemma cc_symm (E : Case2Experiment Ω dγ J dθ de dObs) (i : ℕ) (g : Vec dγ) (w : Ω) :
    (choiceCovariance E i g w).transpose = choiceCovariance E i g w := by
  ext a b
  simp only [choiceCovariance, Matrix.transpose_apply, Matrix.sub_apply, Matrix.diagonal_apply,
    outer]
  by_cases hab : a = b
  · subst hab; rfl
  · rw [if_neg hab, if_neg (Ne.symm hab)]; ring
lemma bias_eq (E : Case2Experiment Ω dγ J dθ de dObs) (n : ℕ) (w : Ω) :
    case2BiasCorrected E n w = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      (E.counterfactual i (E.γHat n w) w +
        dotProduct ((case2HHat E n w)⁻¹.mulVec (case2KGradHat E n w))
          (((insideJacobian E i (E.γHat n w) w).transpose *
            (choiceCovariance E i (E.γHat n w) w)⁻¹).mulVec
            (insideChoice E i w - insideProbability E i (E.γHat n w) w))) := by
  set x : ℕ → ℝ := fun i => E.counterfactual i (E.γHat n w) w +
    dotProduct (Matrix.mulVec ((choiceCovariance E i (E.γHat n w) w)⁻¹ *
      insideJacobian E i (E.γHat n w) w * (case2HHat E n w)⁻¹) (case2KGradHat E n w))
      (insideChoice E i w - insideProbability E i (E.γHat n w) w) with hx
  have h1 : case2BiasCorrected E n w = scalarMean (fun i : Fin n => x i) := rfl
  rw [h1, scalarMean_range x n]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hx]
  rw [dot_cform _ (cc_symm E i _ w)]
lemma zeta_form (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) (i : ℕ) (w : Ω) :
    E.counterfactual i E.γ0 w - case2Kappa0 E μ +
      dotProduct (Matrix.mulVec ((choiceCovariance E i E.γ0 w)⁻¹ * insideJacobian E i E.γ0 w *
        (case2H E μ)⁻¹) (case2KGradientMean E μ))
        (insideChoice E i w - insideProbability E i E.γ0 w) =
    E.counterfactual i E.γ0 w - case2Kappa0 E μ +
      dotProduct ((case2H E μ)⁻¹.mulVec (case2KGradientMean E μ))
        (((insideJacobian E i E.γ0 w).transpose * (choiceCovariance E i E.γ0 w)⁻¹).mulVec
          (insideChoice E i w - insideProbability E i E.γ0 w)) := by
  rw [dot_cform _ (cc_symm E i _ w)]
lemma hkey_eq (E : Case2Experiment Ω dγ J dθ de dObs) (n : ℕ) (w : Ω) (hn : 0 < n)
    (hdet : (case2HHat E n w).det ≠ 0) (e : Vec dγ) :
    ∑ i ∈ Finset.range n, dotProduct ((case2HHat E n w)⁻¹.mulVec (case2KGradHat E n w))
      (((insideJacobian E i (E.γHat n w) w).transpose *
        (choiceCovariance E i (E.γHat n w) w)⁻¹).mulVec
        ((insideJacobian E i (E.γHat n w) w).mulVec e)) =
      n * dotProduct (case2KGradHat E n w) e := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set Hh := case2HHat E n w with hHh
  set ah := Hh⁻¹.mulVec (case2KGradHat E n w) with hah
  let L : Mat dγ dγ →+ ℝ :=
    { toFun := fun M => dotProduct ah (M.mulVec e)
      map_zero' := by simp
      map_add' := by intro M N; simp [Matrix.add_mulVec, dotProduct_add] }
  have hsumM : ∑ i ∈ Finset.range n, ((insideJacobian E i (E.γHat n w) w).transpose *
      (choiceCovariance E i (E.γHat n w) w)⁻¹ * insideJacobian E i (E.γHat n w) w) =
      (n : ℝ) • Hh := by
    rw [hHh]
    unfold case2HHat matrixMean
    rw [smul_smul, mul_inv_cancel₀ hn', one_smul]
    exact (Fin.sum_univ_eq_sum_range (fun i => (insideJacobian E i (E.γHat n w) w).transpose *
      (choiceCovariance E i (E.γHat n w) w)⁻¹ * insideJacobian E i (E.γHat n w) w) n).symm
  have h1 : ∀ i, dotProduct ah (((insideJacobian E i (E.γHat n w) w).transpose *
      (choiceCovariance E i (E.γHat n w) w)⁻¹).mulVec
      ((insideJacobian E i (E.γHat n w) w).mulVec e)) =
      L ((insideJacobian E i (E.γHat n w) w).transpose *
        (choiceCovariance E i (E.γHat n w) w)⁻¹ * insideJacobian E i (E.γHat n w) w) := by
    intro i
    show _ = dotProduct ah (Matrix.mulVec _ e)
    rw [Matrix.mulVec_mulVec]
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← map_sum, hsumM]
  show dotProduct ah (((n : ℝ) • Hh).mulVec e) = _
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, (HHat_isSymm E n w).eq, hah, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec]
end UnstructuredDemand.C2E
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace UnstructuredDemand.C2E
open UnstructuredDemand.P7 UnstructuredDemand.P2K
variable {Ω : Type*} [MeasurableSpace Ω] {dγ J dθ de dObs : ℕ}
variable (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω)
/-- The exact algebraic decomposition of the bias-corrected estimator. -/
lemma expansion (n : ℕ) (w : Ω) (hn : 0 < n) (hdet : (case2HHat E n w).det ≠ 0) :
    Real.sqrt n * (case2BiasCorrected E n w - case2Kappa0 E μ) -
      (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, (E.counterfactual i E.γ0 w - case2Kappa0 E μ +
        dotProduct (Matrix.mulVec ((choiceCovariance E i E.γ0 w)⁻¹ * insideJacobian E i E.γ0 w *
          (case2H E μ)⁻¹) (case2KGradientMean E μ))
          (insideChoice E i w - insideProbability E i E.γ0 w)) =
    Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, E.counterfactual i (E.γHat n w) w -
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, E.counterfactual i E.γ0 w -
        dotProduct (case2KGradHat E n w) (E.γHat n w - E.γ0)) +
      (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
        dotProduct ((case2HHat E n w)⁻¹.mulVec (case2KGradHat E n w))
          ((((insideJacobian E i (E.γHat n w) w).transpose *
              (choiceCovariance E i (E.γHat n w) w)⁻¹) -
            ((insideJacobian E i E.γ0 w).transpose * (choiceCovariance E i E.γ0 w)⁻¹)).mulVec
            (insideChoice E i w - insideProbability E i E.γ0 w)) +
      (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
        dotProduct ((case2HHat E n w)⁻¹.mulVec (case2KGradHat E n w) -
            (case2H E μ)⁻¹.mulVec (case2KGradientMean E μ))
          (((insideJacobian E i E.γ0 w).transpose * (choiceCovariance E i E.γ0 w)⁻¹).mulVec
            (insideChoice E i w - insideProbability E i E.γ0 w)) -
      (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
        dotProduct ((case2HHat E n w)⁻¹.mulVec (case2KGradHat E n w))
          (((insideJacobian E i (E.γHat n w) w).transpose *
              (choiceCovariance E i (E.γHat n w) w)⁻¹).mulVec
            (insideProbability E i (E.γHat n w) w - insideProbability E i E.γ0 w -
              (insideJacobian E i (E.γHat n w) w).mulVec (E.γHat n w - E.γ0))) := by
  rw [bias_eq E n w, Finset.sum_congr rfl fun i _ => zeta_form E μ i w]
  exact global_id n hn (fun i => E.counterfactual i (E.γHat n w) w)
    (fun i => E.counterfactual i E.γ0 w) (case2Kappa0 E μ)
    ((case2HHat E n w)⁻¹.mulVec (case2KGradHat E n w))
    ((case2H E μ)⁻¹.mulVec (case2KGradientMean E μ)) (case2KGradHat E n w)
    (E.γHat n w - E.γ0)
    (fun i => (insideJacobian E i (E.γHat n w) w).transpose *
      (choiceCovariance E i (E.γHat n w) w)⁻¹)
    (fun i => (insideJacobian E i E.γ0 w).transpose * (choiceCovariance E i E.γ0 w)⁻¹)
    (fun i => insideJacobian E i (E.γHat n w) w) (fun i => insideChoice E i w)
    (fun i => insideProbability E i (E.γHat n w) w) (fun i => insideProbability E i E.γ0 w)
    (hkey_eq E n w hn hdet _)
lemma t1_eq (X : XPack E μ) (n : ℕ) (w : Ω) :
    Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, E.counterfactual i (E.γHat n w) w -
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, E.counterfactual i E.γ0 w -
        dotProduct (case2KGradHat E n w) (E.γHat n w - E.γ0)) =
    Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X.kFun (E.γHat n w) (E.obsState i w) -
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X.kFun E.γ0 (E.obsState i w) -
        ∑ l, (E.γHat n w - E.γ0) l * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          fderiv ℝ (fun g => X.kFun g (E.obsState i w)) (E.γHat n w) (Pi.single l 1))) := by
  have hk : ∀ l, case2KGradHat E n w l = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      fderiv ℝ (fun g => X.kFun g (E.obsState i w)) (E.γHat n w) (Pi.single l 1) := by
    intro l
    unfold case2KGradHat
    rw [vecMean_range (fun i => gradient (fun g => E.counterfactual i g w) (E.γHat n w))]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hf : (fun g => E.counterfactual i g w) = fun g => X.kFun g (E.obsState i w) :=
      funext fun g => X.hkrep i g w
    unfold gradient
    rw [hf]
  have hd : dotProduct (case2KGradHat E n w) (E.γHat n w - E.γ0) =
      ∑ l, (E.γHat n w - E.γ0) l * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        fderiv ℝ (fun g => X.kFun g (E.obsState i w)) (E.γHat n w) (Pi.single l 1)) := by
    unfold dotProduct
    exact Finset.sum_congr rfl fun l _ => by rw [hk l, mul_comm]
  rw [hd]
  simp only [X.hkrep]
lemma t2_eq (X : XPack E μ) (n : ℕ) (w : Ω) (hN : E.γHat n w ∈ X.N)
    (hg : ∀ i, GoodObs X.N E.γ0 X.pFun (E.obsState i w, E.choice i w) (X.DW i w) (X.Dσ i w)) :
    (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
        dotProduct ((case2HHat E n w)⁻¹.mulVec (case2KGradHat E n w))
          ((((insideJacobian E i (E.γHat n w) w).transpose *
              (choiceCovariance E i (E.γHat n w) w)⁻¹) -
            ((insideJacobian E i E.γ0 w).transpose * (choiceCovariance E i E.γ0 w)⁻¹)).mulVec
            (insideChoice E i w - insideProbability E i E.γ0 w)) =
    ∑ b, ((case2HHat E n w)⁻¹.mulVec (case2KGradHat E n w)) b *
      ((Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, ∑ j : Fin J,
        (Wsur X.N X.pFun (E.γHat n w) (E.obsState i w) b j -
          Wsur X.N X.pFun E.γ0 (E.obsState i w) b j) *
        (E.choice i w j.castSucc - X.pFun E.γ0 (E.obsState i w) j.castSucc)) := by
  have h := dot_split ((Real.sqrt n)⁻¹) n ((case2HHat E n w)⁻¹.mulVec (case2KGradHat E n w))
    (fun i => ((((insideJacobian E i (E.γHat n w) w).transpose *
              (choiceCovariance E i (E.γHat n w) w)⁻¹) -
            ((insideJacobian E i E.γ0 w).transpose * (choiceCovariance E i E.γ0 w)⁻¹)).mulVec
            (insideChoice E i w - insideProbability E i E.γ0 w)))
  beta_reduce at h
  rw [h]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  have hW : ∀ g ∈ X.N, (insideJacobian E i g w).transpose * (choiceCovariance E i g w)⁻¹ =
      Wsur X.N X.pFun g (E.obsState i w) := fun g hgN => by
    rw [insideJacobian_eq E X.pFun X.hrep, choiceCovariance_eq E X.pFun X.hrep,
      Wsur_eq X.N X.hNo X.pFun _ ((hg i).diffp X.hNo) g hgN]
    rfl
  rw [hW _ hN, hW _ X.hγ0, insideProbability_eq E X.pFun X.hrep]
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Pi.sub_apply, insideChoice, sIn]
lemma t3_eq (n : ℕ) (w : Ω) (hn : 0 < n) :
    (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
        dotProduct ((case2HHat E n w)⁻¹.mulVec (case2KGradHat E n w) -
            (case2H E μ)⁻¹.mulVec (case2KGradientMean E μ))
          (((insideJacobian E i E.γ0 w).transpose * (choiceCovariance E i E.γ0 w)⁻¹).mulVec
            (insideChoice E i w - insideProbability E i E.γ0 w)) =
    ∑ b, (((case2HHat E n w)⁻¹.mulVec (case2KGradHat E n w)) b -
        ((case2H E μ)⁻¹.mulVec (case2KGradientMean E μ)) b) * case2LeadingScore E n w b := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := dot_split ((Real.sqrt n)⁻¹) n ((case2HHat E n w)⁻¹.mulVec (case2KGradHat E n w) -
            (case2H E μ)⁻¹.mulVec (case2KGradientMean E μ))
    (fun i => (((insideJacobian E i E.γ0 w).transpose * (choiceCovariance E i E.γ0 w)⁻¹).mulVec
            (insideChoice E i w - insideProbability E i E.γ0 w)))
  beta_reduce at h
  rw [h]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Pi.sub_apply]
  congr 1
  unfold case2LeadingScore
  rw [Pi.smul_apply, smul_eq_mul, vecMean_range (fun i =>
    (((insideJacobian E i E.γ0 w).transpose * (choiceCovariance E i E.γ0 w)⁻¹).mulVec
            (insideChoice E i w - insideProbability E i E.γ0 w)))]
  have hinv : (Real.sqrt n)⁻¹ = (n : ℝ)⁻¹ * Real.sqrt n := by
    rw [← div_eq_inv_mul, Real.sqrt_div_self]
  rw [hinv]; ring
end UnstructuredDemand.C2E
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.C2
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ J dθ de dObs : ℕ}
open UnstructuredDemand.P7 UnstructuredDemand.P2K UnstructuredDemand.C2E in
/-- (E5) Linear expansion of the individual-choice estimator (proof of Prop. 5). -/
theorem case2_linear_expansion (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA3 : Case2Assumption3 E μ)
    (hγ : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0) (inversePowerRate (1 / 4))) :
    StochLittleO μ (fun n w ↦ Real.sqrt n * (case2BiasCorrected E n w - case2Kappa0 E μ) -
      (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, zeta E μ i w) (fun _ ↦ 1) := by
  obtain ⟨X⟩ := xpack E μ hA3
  obtain ⟨hγδ, hγ2⟩ := rate_facts _ _ hγ
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 X.hNo E.γ0 X.hγ0
  have hconv := ahat_conv E μ X hA3 hγδ
  obtain ⟨D, P⟩ := kfam E μ X
  have hT1 : TP μ (fun n w => Real.sqrt n *
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X.kFun (E.γHat n w) (E.obsState i w) -
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X.kFun E.γ0 (E.obsState i w) -
        ∑ l, (E.γHat n w - E.γ0) l * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          fderiv ℝ (fun g => X.kFun g (E.obsState i w)) (E.γHat n w) (Pi.single l 1)))) :=
    P.taylor 0 E.γHat hγδ hγ2
  have hT2 : TP μ (fun n w => ∑ b, ((case2HHat E n w)⁻¹.mulVec (case2KGradHat E n w)) b *
      ((Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, ∑ j : Fin J,
        (Wsur X.N X.pFun (E.γHat n w) (E.obsState i w) b j -
          Wsur X.N X.pFun E.γ0 (E.obsState i w) b j) *
        (E.choice i w j.castSucc - X.pFun E.γ0 (E.obsState i w) j.castSucc))) :=
    TP.sum _ fun b _ => (BP.of_convP_comp hconv b).mul_TP (ep_term E μ X hγ b)
  have hT3 : TP μ (fun n w => ∑ b, (((case2HHat E n w)⁻¹.mulVec (case2KGradHat E n w)) b -
        ((case2H E μ)⁻¹.mulVec (case2KGradientMean E μ)) b) * case2LeadingScore E n w b) :=
    TP.sum _ fun b _ => (TP.of_convP hconv b).mul_BP (lead_bp E μ X b)
  have hT4 := rem_term E μ X hA3 hγ
  have hsum := ((hT1.add hT2).add hT3).sub hT4
  have hfin := hsum.congr_wp1 (Z := fun n w => Real.sqrt n * (case2BiasCorrected E n w -
      case2Kappa0 E μ) - (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, zeta E μ i w) (by
    refine wp1_eventually ?_ (wp1_and (det_wp1 E μ X hA3 hγδ)
      (wp1_and (hγδ ρ hρ) (wp1_ae (ae_all_iff.2 X.good))))
    filter_upwards [eventually_ge_atTop 1] with n hn w ⟨hdet, hr, hg⟩
    have hN : E.γHat n w ∈ X.N := hball (mem_ball_iff_norm.2 hr)
    have hz : ∑ i ∈ Finset.range n, zeta E μ i w = ∑ i ∈ Finset.range n,
        (E.counterfactual i E.γ0 w - case2Kappa0 E μ +
          dotProduct (Matrix.mulVec ((choiceCovariance E i E.γ0 w)⁻¹ * insideJacobian E i E.γ0 w *
            (case2H E μ)⁻¹) (case2KGradientMean E μ))
            (insideChoice E i w - insideProbability E i E.γ0 w)) := rfl
    rw [hz, expansion E μ n w hn hdet, t1_eq E μ X n w, t2_eq E μ X n w hN hg, t3_eq E μ n w hn])
  rw [stochLittleO_one_iff]
  intro ε hε
  exact wp1_mono (fun n w hw => by rwa [Real.norm_eq_abs]) (TP_iff_wp1.1 hfin ε hε)
end UnstructuredDemand.C2

open UnstructuredDemand UnstructuredDemand.C2


open MeasureTheory ProbabilityTheory Filter Topology


theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ J dθ de dObs : ℕ}
    (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA3 : Case2Assumption3 E μ)
    (hγ : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0) (inversePowerRate (1 / 4))) :
    StochLittleO μ (fun n w ↦ Real.sqrt n * (case2BiasCorrected E n w - case2Kappa0 E μ) -
      (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, zeta E μ i w) (fun _ ↦ 1) := by
  exact UnstructuredDemand.C2.case2_linear_expansion E μ hA3 hγ


