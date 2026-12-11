-- Prove2me | solution 1 for FuchsThesis.Holevo.eq_3_160
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T19:50:22.153634+00:00
-- url     : https://prove2.me/submissions/48e562ae-30e9-41c1-b0ec-9ebd088a99bb

import Theorems.hex_a6.hex_72.Thm_PrettyGoodShadow_eq_11_derivative_log
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_65.hex_e1.Def_FuchsThesis_Holevo_holevoS
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Module
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Definitions.hex_8d.hex_bc.Def_FuchsThesis_Holevo_mixState
import Definitions.hex_b1.hex_78.Def_FuchsThesis_Holevo_eigval
import Definitions.hex_45.hex_83.Def_FuchsThesis_Holevo_eigCoord
import Definitions.hex_e4.hex_43.Def_FuchsThesis_Holevo_lyapInv
import Definitions.hex_3d.hex_7a.Def_FuchsThesis_Holevo_vnEntropy
import Definitions.hex_63.hex_d5.Def_FuchsThesis_Holevo_phi
import Definitions.hex_17.hex_18.Def_PrettyGoodShadow_divS
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Matrix Unitary FuchsThesis.Holevo PrettyGoodShadow Filter MeasureTheory Set
open scoped MatrixOrder ComplexOrder Topology

set_option maxHeartbeats 2000000
private theorem fuchs_trace_product_deriv {d : Type} [Fintype d]
    (F G : ℝ → Matrix d d ℂ) (F' G' : Matrix d d ℂ) (t : ℝ)
    (hF : ∀ i j, HasDerivAt (fun x => F x i j) (F' i j) t)
    (hG : ∀ i j, HasDerivAt (fun x => G x i j) (G' i j) t) :
    HasDerivAt (fun x => (F x * G x).trace.re)
      ((F' * G t).trace.re + (F t * G').trace.re) t := by
  have hc : HasDerivAt (fun x => (F x * G x).trace)
      ((F' * G t).trace + (F t * G').trace) t := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    exact (hF i j).mul (hG j i)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc

private theorem entropy_curvature {d : Type} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℂ) (hA : WildeQIT.IsDensityOperator A) (hB : WildeQIT.IsDensityOperator B)
    (hsupp : ∀ t ∈ Set.Ioo (0 : ℝ) 1, suppProj (mixState A B t) * (B-A) *
      suppProj (mixState A B t) = B-A)
    (hent : ∀ t ∈ Set.Ioo (0 : ℝ) 1, vnEntropy (mixState A B t) =
      -((mixState A B t) * cfc Real.log (mixState A B t)).trace.re)
    (htr : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ((mixState A B t) * divS (mixState A B t) (B-A)).trace.re = 0)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (holevoS A B) t ∧
    HasDerivAt (deriv (holevoS A B)) (-((B-A) * divS (mixState A B t) (B-A)).trace.re) t := by
  classical
  let R := mixState A B
  let D := B - A
  let L := fun s => cfc Real.log (R s)
  let G := fun s => divS (R s) D
  have hmix (s u : ℝ) : R s + (u - s) • D = R u := by
    dsimp only [R, D, mixState]
    module
  have hR (s : ℝ) (i j : d) : HasDerivAt (fun u => R u i j) (D i j) s := by
    have h := ((((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)).smul_const (A i j)).fun_add
      ((hasDerivAt_id s).smul_const (B i j)))
    simpa [R, D, mixState, add_comm, sub_eq_add_neg] using h
  have hlog (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) (i j : d) :
      HasDerivAt (fun x => L x i j) (G s i j) s := by
    have hpos : (R s).PosSemidef :=
      (hA.1.smul (sub_nonneg.mpr hs.2.le)).add (hB.1.smul hs.1.le)
    have h := eq_11_derivative_log (R s) D hpos
      (hB.1.isHermitian.sub hA.1.isHermitian) (hsupp s hs) i j
    have hs' := h.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (by simp)
    simpa only [Function.comp_def, id_eq, one_smul, hmix, L, G] using hs'
  have hfirst (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
      HasDerivAt (holevoS A B)
        (-(D * L s).trace.re + vnEntropy A - vnEntropy B) s := by
    have hp := (fuchs_trace_product_deriv R L D (G s) s (hR s) (hlog s hs)).neg
    have he : HasDerivAt (fun u => vnEntropy (R u)) (-(D * L s).trace.re) s := by
      apply (hp.congr_deriv ?_).congr_of_eventuallyEq
      · filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu using hent u hu
      · change -((D * L s).trace.re + (R s * G s).trace.re) = _
        rw [show (R s * G s).trace.re = 0 from htr s hs, add_zero]
    have hh := (he.fun_sub (((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)).mul_const (vnEntropy A))).fun_sub
      ((hasDerivAt_id s).mul_const (vnEntropy B))
    change HasDerivAt (fun u => vnEntropy (R u) - (1-u) * vnEntropy A - u * vnEntropy B) _ s
    simpa using hh
  refine ⟨(hfirst t ht).differentiableAt, ?_⟩
  have hD (i j : d) : HasDerivAt (fun _ : ℝ => D i j) ((0 : Matrix d d ℂ) i j) t :=
    hasDerivAt_const t _
  have hh := (((fuchs_trace_product_deriv (fun _ => D) L 0 (G t) t hD (hlog t ht)).neg).add_const
    (vnEntropy A)).sub_const (vnEntropy B)
  have fin : HasDerivAt (fun u => -(D * L u).trace.re + vnEntropy A - vnEntropy B)
      (-(D * G t).trace.re) t := by simpa using hh
  apply fin.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using (hfirst u hu).deriv


private theorem fuchs_eigCoord_zero {d : Type} [Fintype d] [DecidableEq d]
    (ρ0 ρ1 : Matrix d d ℂ) (h0 : WildeQIT.IsDensityOperator ρ0)
    (h1 : WildeQIT.IsDensityOperator ρ1) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (j k : d)
    (hz : eigval (mixState ρ0 ρ1 t) j = 0 ∨ eigval (mixState ρ0 ρ1 t) k = 0) :
    eigCoord (mixState ρ0 ρ1 t) (ρ1 - ρ0) j k = 0 := by
  classical
  let R := mixState ρ0 ρ1 t
  have hRt : R.PosSemidef := (h0.1.smul (sub_nonneg.mpr ht.2.le)).add (h1.1.smul ht.1.le)
  have hR := hRt.isHermitian
  let K := eigCoord R (ρ1 - ρ0)
  have hK : K.IsHermitian := by
    simpa only [K, eigCoord, dif_pos hR, star_eq_conjTranspose] using
      isHermitian_conjTranspose_mul_mul (hR.eigenvectorUnitary : Matrix d d ℂ)
        (h1.1.isHermitian.sub h0.1.isHermitian)
  have hcol (i l : d) (hl : eigval R l = 0) : K i l = 0 := by
    let v : d → ℂ := hR.eigenvectorBasis l
    have hv : R *ᵥ v = 0 := by
      have hel : hR.eigenvalues l = 0 := by simpa only [eigval, dif_pos hR] using hl
      simpa only [v,hel,zero_smul] using hR.mulVec_eigenvectorBasis l
    have hquad : (1 - t) • (star v ⬝ᵥ (ρ0 *ᵥ v)) + t • (star v ⬝ᵥ (ρ1 *ᵥ v)) = 0 := by
      have h := (hRt.dotProduct_mulVec_zero_iff v).mpr hv
      simpa only [R, mixState, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul] using h
    have hn₀ := smul_nonneg (sub_nonneg.mpr ht.2.le) (h0.1.dotProduct_mulVec_nonneg v)
    have hn₁ := smul_nonneg ht.1.le (h1.1.dotProduct_mulVec_nonneg v)
    obtain ⟨hz₀,hz₁⟩ := (add_eq_zero_iff_of_nonneg hn₀ hn₁).mp hquad
    have hz0 := (h0.1.dotProduct_mulVec_zero_iff v).mp <|
      (smul_eq_zero.mp hz₀).resolve_left (sub_pos.mpr ht.2).ne'
    have hz1 := (h1.1.dotProduct_mulVec_zero_iff v).mp <|
      (smul_eq_zero.mp hz₁).resolve_left ht.1.ne'
    have hkvec : K *ᵥ Pi.single l 1 = 0 := by
      unfold K eigCoord
      rw [dif_pos hR, ← mulVec_mulVec, hR.eigenvectorUnitary_mulVec, ← mulVec_mulVec]
      change star (hR.eigenvectorUnitary : Matrix d d ℂ) *ᵥ ((ρ1-ρ0) *ᵥ v) = 0
      rw [sub_mulVec, hz1, hz0, sub_zero, mulVec_zero]
    exact congrFun ((mulVec_single_one K l) ▸ hkvec) i
  rcases hz with hj | hk
  · change K j k = 0
    rw [← hK.apply j k, hcol k j hj, star_zero]
  · exact hcol j k hk



private theorem entropy_spectral_facts {d : Type} [Fintype d] [DecidableEq d]
    (S H : Matrix d d ℂ) (hS : S.PosSemidef) (hH : H.IsHermitian) (htrH : H.trace = 0)
    (hn : ∀ i j, eigval S i = 0 ∨ eigval S j = 0 → eigCoord S H i j = 0)
    (hd : let U : Matrix d d ℂ := hS.isHermitian.eigenvectorUnitary
          divS S H = U * Matrix.of (fun j k => if eigval S j = 0 ∨ eigval S k = 0 then 0
            else (phi (eigval S j) (eigval S k) : ℂ) * eigCoord S H j k) * star U) :
    suppProj S * H * suppProj S = H ∧ vnEntropy S = -(S * cfc Real.log S).trace.re ∧
    (S * divS S H).trace.re = 0 ∧
    (H * divS S H).trace.re = ∑ j, ∑ k, if eigval S j + eigval S k ≠ 0 then
      phi (eigval S j) (eigval S k) * ‖eigCoord S H j k‖ ^ 2 else 0 := by
  classical
  let h := hS.isHermitian
  let T := conjStarAlgAut ℂ (Matrix d d ℂ) h.eigenvectorUnitary
  let l := eigval S
  let K := eigCoord S H
  let D : Matrix d d ℂ := diagonal fun i => (l i : ℂ)
  let P : Matrix d d ℂ := diagonal fun i => if l i = 0 then 0 else 1
  let Z : Matrix d d ℂ := Matrix.of fun i j => if l i = 0 ∨ l j = 0 then 0
                       else (phi (l i) (l j) : ℂ) * K i j
  let LogD : Matrix d d ℂ := diagonal fun i => (Real.log (l i) : ℂ)
  have trT (X : Matrix d d ℂ) : (T X).trace = X.trace := by
    simp only [T, conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul]
  have hK : T.symm H = K := by simp only [T, K, eigCoord, dif_pos h, conjStarAlgAut_symm_apply]
  have hHK : H = T K := by rw [← hK, T.apply_symm_apply]
  have hKh : K.IsHermitian := hK ▸ (hH.isSelfAdjoint.map T.symm)
  have hD : S = T D := by
    simpa only [D,l,eigval,dif_pos h,T,Function.comp_def,RCLike.ofReal_eq_complex_ofReal] using h.spectral_theorem
  have hP : suppProj S = T P := by
    rw [suppProj, h.cfc_eq, Matrix.IsHermitian.cfc]
    simp [T, P, l, eigval, h, Function.comp_def, apply_ite]
  have hlog : cfc Real.log S = T LogD := by
    rw [h.cfc_eq, Matrix.IsHermitian.cfc]
    simp [T, LogD, l, eigval, h, Function.comp_def]
  have hZ : divS S H = T Z := hd
  have hk0 : ∀ i j, l i = 0 ∨ l j = 0 → K i j = 0 := hn
  have hge (i : d) : 0 ≤ l i := by simpa [l, eigval, h] using hS.eigenvalues_nonneg i
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hP, hHK, ← map_mul, ← map_mul]
    apply congrArg T
    ext i j
    simp only [P, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hi : l i = 0
    · simp [hi, hk0 i j (Or.inl hi)]
    · by_cases hj : l j = 0
      · simp [hj, hk0 i j (Or.inr hj)]
      · simp [hi, hj]
  · have htr : (S * cfc Real.log S).trace = (D * LogD).trace := by
      calc
        _ = (T D * T LogD).trace := congrArg trace (congrArg₂ (· * ·) hD hlog)
        _ = _ := by rw [← map_mul, trT]
    rw [htr]
    simp [D, LogD, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum, ← Complex.ofReal_mul,
      vnEntropy, Real.negMulLog_eq_neg, l, Finset.sum_neg_distrib]
  · have htr : (S * divS S H).trace = (D * Z).trace := by
      calc
        _ = (T D * T Z).trace := congrArg trace (congrArg₂ (· * ·) hD hZ)
        _ = _ := by rw [← map_mul, trT]
    have hdiag : (D * Z).trace = K.trace := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : l i = 0
      · simp [D, Z, Matrix.diag_apply, Matrix.diagonal_mul, hi, hk0 i i (Or.inl hi)]
      · have hc : (l i : ℂ) ≠ 0 := by exact_mod_cast hi
        simp [D, Z, Matrix.diag_apply, Matrix.diagonal_mul, hi, phi, ← mul_assoc, hc]
    have hzero := congrArg Matrix.trace hHK
    rw [htrH, trT] at hzero
    simp [htr, hdiag, hzero.symm]
  · have htr : (H * divS S H).trace = (Z * K).trace := by
      calc
        _ = (T K * T Z).trace := congrArg trace (congrArg₂ (· * ·) hHK hZ)
        _ = _ := by rw [← map_mul, trT, trace_mul_comm]
    rw [htr]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change (Z i j * K j i).re =
      if l i + l j ≠ 0 then phi (l i) (l j) * ‖K i j‖ ^ 2 else 0
    by_cases hv : l i = 0 ∨ l j = 0
    · simp [Z, hv, hk0 i j hv]
    · have hp : l i + l j ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg
          (lt_of_le_of_ne (hge i) (fun e => hv (Or.inl e.symm))) (hge j))
      simp only [Z, Matrix.of_apply, if_neg hv, if_pos hp, ← hKh.apply j i, mul_assoc]
      change ((phi (l i) (l j) : ℂ) * (K i j * (starRingEnd ℂ) (K i j))).re = _
      rw [Complex.mul_conj']
      norm_cast


private theorem log_kernel_integral (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (fun t : ℝ => (x+t)⁻¹ * (y+t)⁻¹) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), (x+t)⁻¹ * (y+t)⁻¹) = FuchsThesis.Holevo.phi x y := by
  let K := fun t : ℝ => (x+t)⁻¹ * (y+t)⁻¹
  have pos : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ K t := fun t ht =>
    mul_nonneg (inv_nonneg.mpr (hx.le.trans (le_add_of_nonneg_right ht.le)))
      (inv_nonneg.mpr (hy.le.trans (le_add_of_nonneg_right ht.le)))
  suffices h : ∃ F : ℝ → ℝ, (∀ t ∈ Ici (0 : ℝ), HasDerivAt F (K t) t) ∧
      Tendsto F atTop (𝓝 0) ∧ -F 0 = FuchsThesis.Holevo.phi x y by
    obtain ⟨F,hd,hl,hv⟩ := h
    refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd pos hl, ?_⟩
    change (∫ t in Ioi (0 : ℝ), K t) = _
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd pos hl, zero_sub,hv]
  by_cases hxy : x = y
  · subst y
    refine ⟨fun t => -(x+t)⁻¹, ?_, ?_, ?_⟩
    · intro t ht
      have hp := (add_pos_of_pos_of_nonneg hx ht).ne'
      convert! (((hasDerivAt_id t).const_add x).inv hp).neg using 1
      dsimp [K]
      field_simp
    · simpa using (tendsto_atTop_add_const_left atTop x tendsto_id).inv_tendsto_atTop.neg
    · simp [FuchsThesis.Holevo.phi, one_div]
  · let F := fun t : ℝ => (Real.log (x+t) - Real.log (y+t)) / (y-x)
    refine ⟨F, ?_, ?_, ?_⟩
    · intro t ht
      have hxt := (add_pos_of_pos_of_nonneg hx ht).ne'
      have hyt := (add_pos_of_pos_of_nonneg hy ht).ne'
      have hx' := ((hasDerivAt_id t).const_add x).log hxt
      have hy' := ((hasDerivAt_id t).const_add y).log hyt
      convert! (hx'.sub hy').div_const (y-x) using 1
      dsimp [K]
      field_simp [hxt,hyt,sub_ne_zero.mpr (Ne.symm hxy)]
      ring
    · have hat : Tendsto (fun t : ℝ => y+t) atTop atTop :=
        tendsto_atTop_add_const_left atTop y tendsto_id
      have hratio : Tendsto (fun t : ℝ => (x+t)/(y+t)) atTop (𝓝 1) := by
        have h := (hat.inv_tendsto_atTop.const_mul (x-y)).const_add 1
        have h' : Tendsto (fun t : ℝ => 1 + (x-y)*(y+t)⁻¹) atTop (𝓝 1) := by simpa using h
        apply h'.congr'
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        field_simp [(add_pos hy ht).ne']
        ring
      have hlog := ((Real.continuousAt_log one_ne_zero).tendsto.comp hratio).div_const (y-x)
      have hlog' : Tendsto (fun t : ℝ => Real.log ((x+t)/(y+t))/(y-x)) atTop (𝓝 0) := by
        simpa using hlog
      apply hlog'.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp [F,Real.log_div (add_pos hx ht).ne' (add_pos hy ht).ne']
    · simp only [F,FuchsThesis.Holevo.phi,if_neg hxy,add_zero]
      rw [← neg_sub x y, div_neg, neg_neg]


open Matrix MeasureTheory FuchsThesis.Holevo PrettyGoodShadow
open scoped MatrixOrder ComplexOrder

private theorem integral_matrix_sandwich {d : Type} [Fintype d]
    (U V : Matrix d d ℂ) (N : ℝ → Matrix d d ℂ)
    (hi : ∀ j k, IntegrableOn (fun t => N t j k) (Set.Ioi (0 : ℝ))) (a b : d) :
    (∫ t in Set.Ioi (0 : ℝ), (U * N t * V) a b) =
      (U * (Matrix.of fun j k => ∫ t in Set.Ioi (0 : ℝ), N t j k) * V) a b := by
  classical
  simp only [Matrix.mul_apply, Matrix.of_apply]
  have hsum (k : d) : IntegrableOn (fun t => ∑ j, U a j * N t j k) (Set.Ioi (0 : ℝ)) :=
    integrable_finsetSum _ fun j _ => (hi j k).const_mul _
  rw [integral_finsetSum _ (fun k _ => (hsum k).mul_const (V k b))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_mul_const, integral_finsetSum _ (fun j _ => (hi j k).const_mul (U a j))]
  simp only [integral_const_mul]

private theorem divS_spectral {d : Type} [Fintype d] [DecidableEq d]
    (S H : Matrix d d ℂ) (hS : S.PosSemidef)
    :
    let U : Matrix d d ℂ := hS.isHermitian.eigenvectorUnitary
    divS S H = U * Matrix.of (fun j k => if eigval S j = 0 ∨ eigval S k = 0 then 0
      else (phi (eigval S j) (eigval S k) : ℂ) * eigCoord S H j k) * star U := by
  classical
  let U : Matrix d d ℂ := hS.isHermitian.eigenvectorUnitary
  let l := eigval S
  let C := eigCoord S H
  let r := fun (t : ℝ) (j : d) => if l j = 0 then 0 else (l j + t)⁻¹
  let D := fun t => diagonal fun j => (r t j : ℂ)
  let N := fun t => Matrix.of fun j k => ((r t j * r t k : ℝ) : ℂ) * C j k
  have hC : C = star U * H * U := by simp only [C, eigCoord, dif_pos hS.isHermitian, U]
  have hshift (t : ℝ) : shiftInv S t = U * D t * star U := by
    rw [shiftInv, hS.isHermitian.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    simp only [D, r, l, eigval, dif_pos hS.isHermitian, U, Function.comp_def]
    rfl
  have hN (t : ℝ) : D t * C * D t = N t := by
    ext j k
    simp only [D, N, mul_diagonal, diagonal_mul, Matrix.of_apply, Complex.ofReal_mul]
    ring
  have hconj (t : ℝ) : shiftInv S t * H * shiftInv S t = U * N t * star U := by
    rw [hshift, ← hN, hC]
    simp only [Matrix.mul_assoc]
  have hl (j : d) : 0 ≤ l j := by
    simpa only [l, eigval, dif_pos hS.isHermitian] using hS.eigenvalues_nonneg j
  have entry (j k : d) :
      IntegrableOn (fun t => N t j k) (Set.Ioi (0 : ℝ)) ∧
      (∫ t in Set.Ioi (0 : ℝ), N t j k) =
        if l j = 0 ∨ l k = 0 then 0 else (phi (l j) (l k) : ℂ) * C j k := by
    by_cases hj : l j = 0
    · simp [N, r, hj]
    by_cases hk : l k = 0
    · simp [N, r, hk]
    obtain ⟨hint, heq⟩ := log_kernel_integral (l j) (l k) (lt_of_le_of_ne (hl j) (Ne.symm hj))
      (lt_of_le_of_ne (hl k) (Ne.symm hk))
    simp only [N, r, Matrix.of_apply, hj, hk, if_false, or_self]
    refine ⟨(hint.ofReal (𝕜 := ℂ)).mul_const _, ?_⟩
    rw [integral_mul_const, integral_complex_ofReal, heq]
  ext a b
  change (∫ t in Set.Ioi (0 : ℝ), (shiftInv S t * H * shiftInv S t) a b) = _
  simp_rw [hconj]
  rw [integral_matrix_sandwich U (star U) N (fun j k => (entry j k).1)]
  simp only [fun j k => (entry j k).2, U, l, C]


theorem solution {d : Type} [Fintype d] [DecidableEq d] (ρ0 ρ1 : Matrix d d ℂ)
    (h0 : WildeQIT.IsDensityOperator ρ0) (h1 : WildeQIT.IsDensityOperator ρ1)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun s => holevoS ρ0 ρ1 s) t ∧
      HasDerivAt (deriv (fun s => holevoS ρ0 ρ1 s))
        (-∑ j, ∑ k,
          if eigval (mixState ρ0 ρ1 t) j + eigval (mixState ρ0 ρ1 t) k ≠ 0 then
            phi (eigval (mixState ρ0 ρ1 t) j) (eigval (mixState ρ0 ρ1 t) k) *
              ‖eigCoord (mixState ρ0 ρ1 t) (ρ1 - ρ0) j k‖ ^ 2
          else 0)
        t := by
  classical
  let S := mixState ρ0 ρ1
  let H := ρ1 - ρ0
  have hH : H.IsHermitian := h1.1.isHermitian.sub h0.1.isHermitian
  have htr : H.trace = 0 := by simp [H, trace_sub, h0.2, h1.2]
  have hf (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) := by
    have hp : (S u).PosSemidef :=
      (h0.1.smul (sub_nonneg.mpr hu.2.le)).add (h1.1.smul hu.1.le)
    exact entropy_spectral_facts (S u) H hp hH htr
      (fuchs_eigCoord_zero ρ0 ρ1 h0 h1 u hu) (divS_spectral (S u) H hp)
  have h := entropy_curvature ρ0 ρ1 h0 h1 (fun u hu => (hf u hu).1)
    (fun u hu => (hf u hu).2.1) (fun u hu => (hf u hu).2.2.1) t ht
  exact ⟨h.1, h.2.congr_deriv (congrArg Neg.neg (hf t ht).2.2.2)⟩
