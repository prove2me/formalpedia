-- Prove2me | solution 1 for UnstructuredDemand.C2.zeta_version
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T16:01:19.07055+00:00
-- url     : https://prove2.me/submissions/86b6dc0a-e944-4f10-a61e-c4d8fe0f9b8f

import Mathlib
import Definitions.hex_6f.hex_22.Def_UnstructuredDemand_Asymptotics
import Definitions.hex_81.hex_8e.Def_UnstructuredDemand_Case1
import Definitions.hex_b6.hex_a0.Def_UnstructuredDemand_Case2
import Theorems.hex_3f.hex_23.Thm_UnstructuredDemand_local_ulln
import Definitions.hex_f2.hex_c2.Def_UnstructuredDemand_Asymptotics_v2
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
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.C2
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
/-- i.i.d. CLT in characteristic-function form, for a sequence a.e. equal to the
normalized sums. -/
theorem cf_clt (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hXm : ∀ k, Measurable (X k)) (hind : iIndepFun X μ)
    (hid : ∀ k, IdentDistrib (X k) (X 0) μ μ) (hL2 : MemLp (X 0) 2 μ)
    (h0 : ∫ w, X 0 w ∂μ = 0) (v : ℝ) (hv : ∫ w, X 0 w ^ 2 ∂μ = v)
    (S : ℕ → Ω → ℝ) (hS : ∀ n, S n =ᵐ[μ] fun w => (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, X k w)
    (t : ℝ) :
    Tendsto (fun n : ℕ => ∫ w, Complex.exp (((t * S n w : ℝ) : ℂ) * Complex.I) ∂μ) atTop
      (𝓝 ((Real.exp (-(v * t ^ 2) / 2) : ℝ) : ℂ)) := by
  have hVar : Var[X 0; μ] = v := by
    rw [variance_eq_integral (hXm 0).aemeasurable]
    have : μ[X 0] = 0 := h0
    simp only [this, sub_zero]
    exact hv
  have hv0 : 0 ≤ v := hVar ▸ variance_nonneg _ _
  have : IsProbabilityMeasure (gaussianReal 0 (Var[X 0; μ]).toNNReal) := inferInstance
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 (Var[X 0; μ]).toNNReal)
      (gaussianReal 0 (Var[X 0; μ]).toNNReal) := HasLaw.id
  have hT := tendstoInDistribution_inv_sqrt_mul_sum_sub hY hL2 hind hid
  have hcf := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hT.tendsto) t
  simp only [ProbabilityMeasure.coe_mk] at hcf
  have h0' : μ[X 0] = 0 := h0
  have heq : ∀ n : ℕ, ∫ w, Complex.exp (((t * S n w : ℝ) : ℂ) * Complex.I) ∂μ =
      charFun (μ.map (fun ω ↦ (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - n * μ[X 0]))) t := by
    intro n
    rw [charFun_apply_real, integral_map (hT.forall_aemeasurable n) (by fun_prop)]
    refine integral_congr_ae ?_
    filter_upwards [hS n] with w hw
    rw [hw, h0']
    simp only [mul_zero, sub_zero]
    congr 1
    push_cast
    ring
  simp_rw [heq]
  convert hcf using 2
  rw [Measure.map_id, charFun_gaussianReal]
  rw [hVar, Real.coe_toNNReal _ hv0]
  push_cast
  congr 1
  ring
end UnstructuredDemand.C2
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal
namespace UnstructuredDemand.C2
open UnstructuredDemand.P7
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ J dθ de dObs : ℕ}
noncomputable def bvec (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) : Vec dγ :=
  (case2H E μ)⁻¹.mulVec (case2KGradientMean E μ)
lemma Vof_transpose (σ : Vec (J + 1)) : (Vof σ).transpose = Vof σ := by
  unfold Vof
  rw [Matrix.transpose_sub, Matrix.diagonal_transpose]
  congr 1
  ext i j
  simp [outer, mul_comm]
lemma dot_mulVec_tr {m k : ℕ} (B : Mat m k) (x : Vec m) (y : Vec k) :
    dotProduct x (B.mulVec y) = dotProduct (B.transpose.mulVec x) y := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
lemma dot_weights {k m : ℕ} (V : Mat k k) (hV : V.transpose = V) (Jm : Mat k m) (y : Vec m)
    (u : Vec k) :
    dotProduct (V⁻¹.mulVec (Jm.mulVec y)) u = dotProduct y ((Jm.transpose * V⁻¹).mulVec u) := by
  rw [dotProduct_comm, dot_mulVec_tr, dot_mulVec_tr, dotProduct_comm, Matrix.transpose_nonsing_inv,
    hV, Matrix.mulVec_mulVec]
lemma zeta_eq (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) (P : A3Pack E μ)
    (i : ℕ) (w : Ω) : zeta E μ i w = E.counterfactual i E.γ0 w - case2Kappa0 E μ +
      dotProduct (bvec E μ) (sTil P.pFun E.γ0 (E.obsState i w, E.choice i w)) := by
  unfold zeta cPop
  congr 1
  rw [insideJacobian_eq E P.pFun P.hrep, choiceCovariance_eq E P.pFun P.hrep,
    insideProbability_eq E P.pFun P.hrep]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_weights _ (Vof_transpose _)]
  rfl
/-- `b ⬝ sSur` as a sum over inside choices. -/
noncomputable def beta (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) (P : A3Pack E μ)
    (y : Vec dObs) (j : Fin J) : ℝ :=
  ∑ a, bvec E μ a * Wsur P.N P.pFun E.γ0 y a j
lemma dot_sSur (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : A3Pack E μ) (x : Vec dObs × Vec (J + 1)) :
    dotProduct (bvec E μ) (sSur P.N P.pFun E.γ0 x) =
      ∑ j, beta E μ P x.1 j * (x.2 j.castSucc - P.pFun E.γ0 x.1 j.castSucc) := by
  unfold dotProduct beta
  simp_rw [sSur_expand E μ P x, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  ring
lemma int_mul_bddC {f g : Ω → ℝ} {μ : Measure Ω} (hf : Integrable f μ) (M : ℝ)
    (hg : AEStronglyMeasurable g μ) (hb : ∀ᵐ w ∂μ, |g w| ≤ M) :
    Integrable (fun w => f w * g w) μ := by
  refine (hf.norm.mul_const M).mono' (hf.aestronglyMeasurable.mul hg) ?_
  filter_upwards [hb] with w hw
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
lemma int_mul_bdd {f g : Ω → ℝ} {μ : Measure Ω} (hf : Integrable f μ)
    (hg : AEStronglyMeasurable g μ) (hb : ∀ᵐ w ∂μ, |g w| ≤ 1) :
    Integrable (fun w => f w * g w) μ := by
  refine hf.norm.mono' (hf.aestronglyMeasurable.mul hg) ?_
  filter_upwards [hb] with w hw
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) hw
lemma quad_beta (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) (P : A3Pack E μ)
    (y : Vec dObs) (hu : IsUnit (Vof (P.pFun E.γ0 y))) :
    dotProduct (fun j => beta E μ P y j) ((Vof (P.pFun E.γ0 y)).mulVec (fun j => beta E μ P y j)) =
      dotProduct (bvec E μ) ((Qsur P.N P.pFun E.γ0 y).mulVec (bvec E μ)) := by
  set V := Vof (P.pFun E.γ0 y)
  set Jm := Jsur P.N P.pFun E.γ0 y
  have hβ : (fun j => beta E μ P y j) = V⁻¹.mulVec (Jm.mulVec (bvec E μ)) := by
    have e : (fun j => beta E μ P y j) = (Wsur P.N P.pFun E.γ0 y).transpose.mulVec (bvec E μ) := by
      funext j
      simp only [beta, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [e, Matrix.mulVec_mulVec]
    congr 1
    show ((Jsur P.N P.pFun E.γ0 y).transpose * V⁻¹).transpose = V⁻¹ * Jm
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
      Vof_transpose]
  have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).1 hu
  have hVV : V.mulVec (V⁻¹.mulVec (Jm.mulVec (bvec E μ))) = Jm.mulVec (bvec E μ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rw [hβ, hVV, dot_weights V (Vof_transpose _) Jm, Matrix.mulVec_mulVec]
  rfl
lemma isUnit_of_quad_pos' {k : ℕ} (A : Mat k k) (hpos : ∀ x : Vec k, x ≠ 0 → 0 < quadForm A x) :
    IsUnit A.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  by_contra hne
  have hz : x - y ≠ 0 := sub_ne_zero.2 hne
  have := hpos _ hz
  unfold quadForm at this
  rw [Matrix.mulVec_sub, hxy, sub_self, dotProduct_zero] at this
  exact lt_irrefl _ this
theorem zeta_version (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA3 : Case2Assumption3 E μ) :
    ∃ X : ℕ → Ω → ℝ, (∀ k, Measurable (X k)) ∧ iIndepFun X μ ∧
      (∀ k, IdentDistrib (X k) (X 0) μ μ) ∧ MemLp (X 0) 2 μ ∧ ∫ w, X 0 w ∂μ = 0 ∧
      ∫ w, X 0 w ^ 2 ∂μ = case2Variance E μ ∧ ∀ i, zeta E μ i =ᵐ[μ] X i := by
  obtain ⟨P⟩ := a3pack E μ hA3
  obtain ⟨-, -, hγΓ, -, -, -, -, -, ⟨kFun, pFun', hfm, hrep⟩, -, -, -,
    ⟨N', -, hγN', -, -, ⟨Dk, hDk⟩, -, -⟩, hHpd⟩ := hA3
  set κ0 := case2Kappa0 E μ with hκ0
  set b := bvec E μ with hb
  set kF : Vec dObs → ℝ := kFun E.γ0 with hkF
  have hkFm : Measurable kF := (hfm E.γ0 hγΓ).1
  have hkrep : ∀ i w, E.counterfactual i E.γ0 w = kF (E.obsState i w) := fun i w => (hrep i E.γ0 w).1
  set ξ : ℕ → Ω → Vec dObs × Vec (J + 1) := fun i w => (E.obsState i w, E.choice i w) with hξ
  set Fz : Vec dObs × Vec (J + 1) → ℝ := fun x =>
    kF x.1 - κ0 + dotProduct b (sSur P.N P.pFun E.γ0 x) with hFz
  have hsSm : Measurable (fun x : Vec dObs × Vec (J + 1) => dotProduct b (sSur P.N P.pFun E.γ0 x)) := by
    unfold dotProduct
    exact Finset.measurable_sum _ fun a _ =>
      (meas_sSur P.N P.pFun P.hpm E.γ0 P.hγ0 a).const_mul _
  have hFzm : Measurable Fz := ((hkFm.comp measurable_fst).sub_const _).add hsSm
  set X : ℕ → Ω → ℝ := fun k w => Fz (ξ k w) with hX
  have hXm : ∀ k, Measurable (X k) := fun k => hFzm.comp (P.hξm k)
  have hind : iIndepFun X μ := P.hind.comp (fun _ => Fz) (fun _ => hFzm)
  have hid : ∀ k, IdentDistrib (X k) (X 0) μ μ := fun k => (P.hid k).comp hFzm
  have hzae : ∀ i, zeta E μ i =ᵐ[μ] X i := by
    intro i
    filter_upwards [P.good i] with w hw
    rw [zeta_eq E μ P, ← sSur_eq P.N P.hNo P.pFun _ (hw.diffp P.hNo) E.γ0 P.hγ0, hkrep]
  have hSae : ∀ n : ℕ, (fun w => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, zeta E μ i w) =ᵐ[μ]
      fun w => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i w := by
    intro n
    filter_upwards [ae_all_iff.2 hzae] with w hw
    simp only [hw]
  set x0 := E.obsState 0
  have hx0 : Measurable x0 := P.hobs 0
  have hk2 : MemLp (fun w => kF (x0 w)) 2 μ := by
    have h := memLp_abs_of_rpow (μ := μ) (Dk 0) (p := 2) (by norm_num) (hDk 0).1
    rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by simp] at h
    refine h.of_le (hkFm.comp hx0).aestronglyMeasurable ?_
    filter_upwards [(hDk 0).2] with w hw
    have h1 := (hw.2.2 E.γ0 hγN').1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    have h2 : |kF (x0 w)| ≤ ‖(fun _ : Fin 1 => E.counterfactual 0 E.γ0 w)‖ := by
      rw [hkrep]
      exact (norm_le_pi_norm (fun _ : Fin 1 => kF (x0 w)) 0)
    exact (h2.trans h1).trans (le_abs_self _)
  have hκ : ∫ w, kF (x0 w) ∂μ = κ0 := by
    rw [hκ0]; unfold case2Kappa0; simp only [hkrep]; rfl
  set C : ℝ := ∑ a, |b a|
  have hβm : ∀ j, Measurable (fun y => beta E μ P y j) := fun j =>
    Finset.measurable_sum _ fun a _ => (meas_Wsur P.N P.pFun P.hpm E.γ0 P.hγ0 a j).const_mul _
  have hβL2 : ∀ j, MemLp (fun w => beta E μ P (x0 w) j) 2 μ := by
    intro j
    refine (P.hDW.const_mul C).of_le ((hβm j).comp hx0).aestronglyMeasurable ?_
    filter_upwards [P.good 0] with w hw
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a, |b a * Wsur P.N P.pFun E.γ0 (x0 w) a j| ≤ ∑ a, |b a| * P.DW 0 w := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul, Wsur_eq P.N P.hNo P.pFun _ (hw.diffp P.hNo) E.γ0 P.hγ0]
          exact mul_le_mul_of_nonneg_left (hw.bW E.γ0 P.hγ0 a j) (abs_nonneg _)
      _ = C * P.DW 0 w := by rw [← Finset.sum_mul]
      _ ≤ |C * P.DW 0 w| := le_abs_self _
  set u : Fin J → Ω → ℝ := fun j w => E.choice 0 w j.castSucc - P.pFun E.γ0 (x0 w) j.castSucc
    with hu
  set σf : Fin J → Ω → ℝ := fun j w => P.pFun E.γ0 (x0 w) j.castSucc with hσf
  set cf : Fin J → Ω → ℝ := fun j w => E.choice 0 w j.castSucc with hcf
  have hσm : ∀ j, Measurable (σf j) := fun j => (meas_p P.N P.pFun P.hpm E.γ0 P.hγ0 _).comp hx0
  have hcm : ∀ j, Measurable (cf j) := fun j => (measurable_pi_apply _).comp (P.hch 0)
  have hσb : ∀ j, ∀ᵐ w ∂μ, |σf j w| ≤ 1 := fun j => by
    filter_upwards [P.good 0] with w hw
    obtain ⟨h1, h2⟩ := hw.p0_bounds P.hγ0 j.castSucc
    simp only at h1 h2
    rw [abs_of_pos h1]; exact h2
  have hcb : ∀ j, ∀ᵐ w ∂μ, |cf j w| ≤ 1 := fun j => by
    filter_upwards [P.good 0] with w hw
    have h := hw.c01 j.castSucc
    simp only at h
    simp only [hcf]
    rcases h with h | h <;> simp [h]
  have hub : ∀ j, ∀ᵐ w ∂μ, |u j w| ≤ 1 := fun j => by
    filter_upwards [P.good 0] with w hw
    exact hw.abs_resid_le P.hγ0 j.castSucc
  have hum : ∀ j, Measurable (u j) := fun j => (hcm j).sub (hσm j)
  set Kc : Ω → ℝ := fun w => kF (x0 w) - κ0 with hKcdef
  set B : Ω → ℝ := fun w => ∑ j, beta E μ P (x0 w) j * u j w with hBdef
  have hXdec : ∀ w, X 0 w = Kc w + B w := by
    intro w
    simp only [hX, hFz, hξ, hKcdef, hBdef, hu]
    rw [dot_sSur E μ P]
  have hKc : MemLp Kc 2 μ := hk2.sub (memLp_const κ0)
  have hβu : ∀ j, MemLp (fun w => beta E μ P (x0 w) j * u j w) 2 μ := by
    intro j
    refine (hβL2 j).of_le (((hβm j).comp hx0).mul (hum j)).aestronglyMeasurable ?_
    filter_upwards [hub j] with w hw
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hw
  have hB : MemLp B 2 μ := by
    have := memLp_finsetSum' (μ := μ) (p := 2) Finset.univ (fun j _ => hβu j)
    convert this using 1
    funext w; simp [hBdef, Finset.sum_apply]
  have hX0 : X 0 = fun w => Kc w + B w := funext hXdec
  have hL2 : MemLp (X 0) 2 μ := by rw [hX0]; exact hKc.add hB
  have hcmean : ∀ (F : Vec dObs → ℝ), Measurable F → Integrable (fun w => F (x0 w)) μ → ∀ j,
      ∫ w, F (x0 w) * cf j w ∂μ = ∫ w, F (x0 w) * σf j w ∂μ := fun F hF hFi j =>
    cond_mean E μ P 0 F hF hFi j.castSucc
  have hint_bdd : ∀ (F : Ω → ℝ) (g : Ω → ℝ), Integrable F μ → Measurable g →
      (∀ᵐ w ∂μ, |g w| ≤ 1) → Integrable (fun w => F w * g w) μ := fun F g hF hg hgb =>
    int_mul_bdd hF hg.aestronglyMeasurable hgb
  have hmean_u : ∀ (F : Vec dObs → ℝ), Measurable F → Integrable (fun w => F (x0 w)) μ → ∀ j,
      ∫ w, F (x0 w) * u j w ∂μ = 0 := by
    intro F hF hFi j
    have e : (fun w => F (x0 w) * u j w) = fun w => F (x0 w) * cf j w - F (x0 w) * σf j w := by
      funext w; simp only [hu, hcf, hσf]; ring
    rw [e, integral_sub (hint_bdd _ _ hFi (hcm j) (hcb j)) (hint_bdd _ _ hFi (hσm j) (hσb j)),
      hcmean F hF hFi j, sub_self]
  have honehot : ∀ j j', ∀ᵐ w ∂μ, cf j w * cf j' w = if j = j' then cf j w else 0 := by
    intro j j'
    filter_upwards [P.good 0] with w hw
    have h01 := hw.c01
    have hs := hw.csum
    simp only at h01 hs
    split_ifs with hjj
    · subst hjj; rcases h01 j.castSucc with h | h <;> simp [hcf, h]
    · rcases h01 j.castSucc with h | h
      · simp [hcf, h]
      · rcases h01 j'.castSucc with h' | h'
        · simp [hcf, h']
        · exfalso
          have hne : j.castSucc ≠ j'.castSucc := fun e => hjj (Fin.castSucc_injective _ e)
          have hle : E.choice 0 w j.castSucc + E.choice 0 w j'.castSucc ≤ ∑ k, E.choice 0 w k := by
            rw [← Finset.sum_pair hne]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun k _ _ => by rcases h01 k with h | h <;> simp [h])
          rw [h, h', hs] at hle; norm_num at hle
  have hσσb : ∀ j j', ∀ᵐ w ∂μ, |σf j w * σf j' w| ≤ 1 := fun j j' => by
    filter_upwards [hσb j, hσb j'] with w h1 h2
    rw [abs_mul]; nlinarith [abs_nonneg (σf j w), abs_nonneg (σf j' w)]
  have hcov : ∀ (F : Vec dObs → ℝ), Measurable F → Integrable (fun w => F (x0 w)) μ → ∀ j j',
      ∫ w, F (x0 w) * (u j w * u j' w) ∂μ =
        ∫ w, F (x0 w) * Vof (P.pFun E.γ0 (x0 w)) j j' ∂μ := by
    intro F hF hFi j j'
    have hae : (fun w => F (x0 w) * (u j w * u j' w)) =ᵐ[μ] fun w =>
        (if j = j' then F (x0 w) * cf j w else 0) - (F (x0 w) * σf j' w) * cf j w
          - (F (x0 w) * σf j w) * cf j' w + F (x0 w) * (σf j w * σf j' w) := by
      filter_upwards [honehot j j'] with w hw
      have e : u j w * u j' w = cf j w * cf j' w - cf j w * σf j' w - σf j w * cf j' w +
          σf j w * σf j' w := by simp only [hu, hcf, hσf]; ring
      rw [e, hw]; split_ifs <;> ring
    rw [integral_congr_ae hae]
    have hFσ : ∀ k, Integrable (fun w => F (x0 w) * σf k w) μ := fun k =>
      hint_bdd _ _ hFi (hσm k) (hσb k)
    have i1 : Integrable (fun w => if j = j' then F (x0 w) * cf j w else 0) μ := by
      split_ifs
      · exact hint_bdd _ _ hFi (hcm j) (hcb j)
      · exact integrable_zero _ _ _
    have i1' : Integrable (fun w => if j = j' then F (x0 w) * σf j w else 0) μ := by
      split_ifs
      · exact hFσ j
      · exact integrable_zero _ _ _
    have i2 : Integrable (fun w => (F (x0 w) * σf j' w) * cf j w) μ :=
      hint_bdd _ _ (hFσ j') (hcm j) (hcb j)
    have i3 : Integrable (fun w => (F (x0 w) * σf j w) * cf j' w) μ :=
      hint_bdd _ _ (hFσ j) (hcm j') (hcb j')
    have i4 : Integrable (fun w => F (x0 w) * (σf j w * σf j' w)) μ :=
      hint_bdd _ _ hFi ((hσm j).mul (hσm j')) (hσσb j j')
    have hA := integral_add ((i1.sub i2).sub i3) i4
    have hB := integral_sub (i1.sub i2) i3
    have hC := integral_sub i1 i2
    simp only [Pi.sub_apply] at hA hB hC
    rw [hA, hB, hC]
    have hFσm : ∀ k : Fin J, Measurable (fun y => F y * P.pFun E.γ0 y k.castSucc) := fun k =>
      hF.mul (meas_p P.N P.pFun P.hpm E.γ0 P.hγ0 _)
    have e1 : ∫ w, (if j = j' then F (x0 w) * cf j w else 0) ∂μ =
        ∫ w, (if j = j' then F (x0 w) * σf j w else 0) ∂μ := by
      split_ifs
      · exact hcmean F hF hFi j
      · rfl
    have e2 : ∫ w, (F (x0 w) * σf j' w) * cf j w ∂μ = ∫ w, F (x0 w) * (σf j w * σf j' w) ∂μ := by
      rw [hcmean (fun y => F y * P.pFun E.γ0 y j'.castSucc) (hFσm j') (hFσ j') j]
      congr 1; funext w; ring
    have e3 : ∫ w, (F (x0 w) * σf j w) * cf j' w ∂μ = ∫ w, F (x0 w) * (σf j w * σf j' w) ∂μ := by
      rw [hcmean (fun y => F y * P.pFun E.γ0 y j.castSucc) (hFσm j) (hFσ j) j']
      congr 1; funext w; simp only [hσf]; ring
    have eV : (fun w => F (x0 w) * Vof (P.pFun E.γ0 (x0 w)) j j') = fun w =>
        (if j = j' then F (x0 w) * σf j w else 0) - F (x0 w) * (σf j w * σf j' w) := by
      funext w
      simp only [Vof, Matrix.sub_apply, Matrix.diagonal_apply, outer, sIn, hσf]
      split_ifs <;> ring
    have hD := integral_sub i1' i4
    rw [e1, e2, e3, eV, hD]
    ring
  have hκint : Integrable (fun w => kF (x0 w)) μ := hk2.integrable one_le_two
  have hβint : ∀ j, Integrable (fun w => beta E μ P (x0 w) j) μ := fun j =>
    (hβL2 j).integrable one_le_two
  have hKcint0 : ∫ w, Kc w ∂μ = 0 := by
    simp only [hKcdef]
    rw [integral_sub hκint (integrable_const _), hκ, integral_const]
    simp
  have hBint0 : ∫ w, B w ∂μ = 0 := by
    simp only [hBdef]
    rw [integral_finsetSum _ (fun j _ => (hβu j).integrable one_le_two)]
    exact Finset.sum_eq_zero fun j _ => hmean_u (fun y => beta E μ P y j) (hβm j) (hβint j) j
  have h0 : ∫ w, X 0 w ∂μ = 0 := by
    rw [hX0, integral_add (hKc.integrable one_le_two) (hB.integrable one_le_two), hKcint0, hBint0,
      add_zero]
  have hKB : ∫ w, Kc w * B w ∂μ = 0 := by
    have e : (fun w => Kc w * B w) = fun w =>
        ∑ j, ((kF (x0 w) - κ0) * beta E μ P (x0 w) j) * u j w := by
      funext w
      simp only [hKcdef, hBdef, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, integral_finsetSum _ (fun j _ => hint_bdd _ _
      (integrable_prod_of_memLp hKc (hβL2 j)) (hum j) (hub j))]
    exact Finset.sum_eq_zero fun j _ => hmean_u (fun y => (kF y - κ0) * beta E μ P y j)
      ((hkFm.sub_const _).mul (hβm j)) (integrable_prod_of_memLp hKc (hβL2 j)) j
  have huub : ∀ j j', ∀ᵐ w ∂μ, |u j w * u j' w| ≤ 1 := fun j j' => by
    filter_upwards [hub j, hub j'] with w h1 h2
    rw [abs_mul]; nlinarith [abs_nonneg (u j w), abs_nonneg (u j' w)]
  have hββ : ∀ j j', Integrable (fun w => beta E μ P (x0 w) j * beta E μ P (x0 w) j') μ :=
    fun j j' => integrable_prod_of_memLp (hβL2 j) (hβL2 j')
  have hBB : ∫ w, B w ^ 2 ∂μ = ∑ j, ∑ j', ∫ w, beta E μ P (x0 w) j * beta E μ P (x0 w) j' *
      Vof (P.pFun E.γ0 (x0 w)) j j' ∂μ := by
    have e : (fun w => B w ^ 2) = fun w => ∑ j, ∑ j',
        (beta E μ P (x0 w) j * beta E μ P (x0 w) j') * (u j w * u j' w) := by
      funext w
      simp only [hBdef, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
    have hint : ∀ j j', Integrable (fun w => (beta E μ P (x0 w) j * beta E μ P (x0 w) j') *
        (u j w * u j' w)) μ := fun j j' =>
      hint_bdd _ (fun w => u j w * u j' w) (hββ j j') ((hum j).mul (hum j')) (huub j j')
    rw [e, integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun j' _ => hint j j'))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ (fun j' _ => hint j j')]
    exact Finset.sum_congr rfl fun j' _ => hcov (fun y => beta E μ P y j * beta E μ P y j')
      ((hβm j).mul (hβm j')) (hββ j j') j j'
  have hVm : ∀ j j', Measurable (fun w => Vof (P.pFun E.γ0 (x0 w)) j j') := fun j j' =>
    (meas_Vof P.N P.pFun P.hpm E.γ0 P.hγ0 j j').comp hx0
  have hVb : ∀ j j', ∀ᵐ w ∂μ, |Vof (P.pFun E.γ0 (x0 w)) j j'| ≤ 2 := by
    intro j j'
    filter_upwards [hσb j, hσb j', hσσb j j'] with w h1 h2 h3
    simp only [hσf] at h1 h2 h3
    simp only [Vof, Matrix.sub_apply, Matrix.diagonal_apply, outer, sIn]
    split_ifs with hjj
    · subst hjj
      calc _ ≤ |P.pFun E.γ0 (x0 w) j.castSucc| +
            |P.pFun E.γ0 (x0 w) j.castSucc * P.pFun E.γ0 (x0 w) j.castSucc| := abs_sub _ _
        _ ≤ 2 := by linarith
    · rw [zero_sub, abs_neg]; linarith
  have hVint : ∀ j j', Integrable (fun w => beta E μ P (x0 w) j * beta E μ P (x0 w) j' *
      Vof (P.pFun E.γ0 (x0 w)) j j') μ := fun j j' =>
    int_mul_bddC (hββ j j') 2 (hVm j j').aestronglyMeasurable (hVb j j')
  have hβVβ : ∀ w, dotProduct (fun j => beta E μ P (x0 w) j)
      ((Vof (P.pFun E.γ0 (x0 w))).mulVec (fun j => beta E μ P (x0 w) j)) =
      ∑ j, ∑ j', beta E μ P (x0 w) j * beta E μ P (x0 w) j' * Vof (P.pFun E.γ0 (x0 w)) j j' := by
    intro w
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
  have hS1 : ∑ j, ∑ j', ∫ w, beta E μ P (x0 w) j * beta E μ P (x0 w) j' *
      Vof (P.pFun E.γ0 (x0 w)) j j' ∂μ = ∫ w, dotProduct (fun j => beta E μ P (x0 w) j)
      ((Vof (P.pFun E.γ0 (x0 w))).mulVec (fun j => beta E μ P (x0 w) j)) ∂μ := by
    simp_rw [hβVβ]
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun j' _ => hVint j j'))]
    exact Finset.sum_congr rfl fun j _ => (integral_finsetSum _ (fun j' _ => hVint j j')).symm
  have hS2 : ∫ w, dotProduct (fun j => beta E μ P (x0 w) j)
      ((Vof (P.pFun E.γ0 (x0 w))).mulVec (fun j => beta E μ P (x0 w) j)) ∂μ =
      ∫ w, dotProduct b ((Qsur P.N P.pFun E.γ0 (x0 w)).mulVec b) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [P.good 0] with w hw
    exact quad_beta E μ P (x0 w) (isUnit_Vof _ hw.pos0 (hw.sum1 E.γ0 P.hγ0))
  have hQint : ∀ a a', Integrable (fun w => Qsur P.N P.pFun E.γ0 (x0 w) a a') μ := by
    intro a a'
    refine ((integrable_prod_of_memLp P.hDW P.hDσ).const_mul (J : ℝ)).mono'
      ((meas_Qsur P.N P.pFun P.hpm E.γ0 P.hγ0 a a').comp hx0).aestronglyMeasurable ?_
    filter_upwards [P.good 0] with w hw
    rw [Real.norm_eq_abs, Qsur_eq P.N P.hNo P.pFun _ (hw.diffp P.hNo) E.γ0 P.hγ0]
    exact hw.bound_Q P.hNo E.γ0 P.hγ0 a a'
  have hHab : ∀ a a', case2H E μ a a' = ∫ w, Qsur P.N P.pFun E.γ0 (x0 w) a a' ∂μ := by
    intro a a'
    rw [H_eq E P.pFun P.hrep]
    refine integral_congr_ae ?_
    filter_upwards [P.good 0] with w hw
    rw [Qsur_eq P.N P.hNo P.pFun _ (hw.diffp P.hNo) E.γ0 P.hγ0]
  have hS3 : ∫ w, dotProduct b ((Qsur P.N P.pFun E.γ0 (x0 w)).mulVec b) ∂μ =
      dotProduct b ((case2H E μ).mulVec b) := by
    have e : ∀ w, dotProduct b ((Qsur P.N P.pFun E.γ0 (x0 w)).mulVec b) =
        ∑ a, ∑ a', (b a * b a') * Qsur P.N P.pFun E.γ0 (x0 w) a a' := by
      intro w
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring
    simp_rw [e]
    rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun a' _ => (hQint a a').const_mul _))]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ (fun a' _ => (hQint a a').const_mul _)]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [integral_const_mul, hHab]
    ring
  have hHu : IsUnit (case2H E μ).det := isUnit_of_quad_pos' _ hHpd.2
  have hHb : (case2H E μ).mulVec b = case2KGradientMean E μ := by
    rw [hb, bvec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hHu, Matrix.one_mulVec]
  have hvar : ∫ w, Kc w ^ 2 ∂μ = variance (E.counterfactual 0 E.γ0) μ := by
    have hk' : E.counterfactual 0 E.γ0 = fun w => kF (x0 w) := funext (hkrep 0)
    rw [variance_eq_integral (by rw [hk']; exact (hkFm.comp hx0).aemeasurable)]
    have hm : μ[E.counterfactual 0 E.γ0] = κ0 := by rw [hκ0]; rfl
    rw [hm, hk']
  have hv : ∫ w, X 0 w ^ 2 ∂μ = case2Variance E μ := by
    have e : (fun w => X 0 w ^ 2) = fun w => Kc w ^ 2 + 2 * (Kc w * B w) + B w ^ 2 := by
      funext w; rw [hXdec]; ring
    rw [e]
    have i1 := hKc.integrable_sq
    have i2 := (integrable_prod_of_memLp hKc hB).const_mul 2
    have i3 := hB.integrable_sq
    have hA := integral_add (i1.add i2) i3
    have hA' := integral_add i1 i2
    simp only [Pi.add_apply] at hA hA'
    rw [hA, hA', integral_const_mul, hKB, hvar, hBB, hS1, hS2, hS3, hHb]
    unfold case2Variance quadForm
    rw [dotProduct_comm]
    simp [hb, bvec]
  exact ⟨X, hXm, hind, hid, hL2, h0, hv, hzae⟩
theorem zeta_charFun (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA3 : Case2Assumption3 E μ) :
    (∀ n : ℕ, AEMeasurable (fun w => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, zeta E μ i w) μ) ∧
    ∀ t : ℝ, Tendsto (fun n : ℕ => ∫ w, Complex.exp
        (((t * ((Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, zeta E μ i w)) : ℝ) * Complex.I) ∂μ)
      atTop (𝓝 ((Real.exp (-(case2Variance E μ * t ^ 2) / 2) : ℝ) : ℂ)) := by
  obtain ⟨X, hXm, hind, hid, hL2, h0, hv, hzae⟩ := zeta_version E μ hA3
  have hSae : ∀ n : ℕ, (fun w => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, zeta E μ i w) =ᵐ[μ]
      fun w => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i w := by
    intro n
    filter_upwards [ae_all_iff.2 hzae] with w hw
    simp only [hw]
  refine ⟨fun n => ?_, fun t => cf_clt μ X hXm hind hid hL2 h0 _ hv _ hSae t⟩
  have hm : Measurable (fun w => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i w) :=
    (Finset.measurable_sum _ fun i _ => hXm i).const_mul _
  exact hm.aemeasurable.congr (hSae n).symm
end UnstructuredDemand.C2

open UnstructuredDemand UnstructuredDemand.C2


open MeasureTheory ProbabilityTheory Filter Topology


theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ J dθ de dObs : ℕ}
    (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA3 : Case2Assumption3 E μ) :
    ∃ X : ℕ → Ω → ℝ, (∀ k, Measurable (X k)) ∧ iIndepFun X μ ∧
      (∀ k, IdentDistrib (X k) (X 0) μ μ) ∧ MemLp (X 0) 2 μ ∧ ∫ w, X 0 w ∂μ = 0 ∧
      ∫ w, X 0 w ^ 2 ∂μ = case2Variance E μ ∧ ∀ i, zeta E μ i =ᵐ[μ] X i := by
  exact UnstructuredDemand.C2.zeta_version E μ hA3


