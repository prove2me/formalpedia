-- Prove2me | solution 1 for FasterRandDD.theorem_S5
-- status  : ACCEPTED   (prove)
-- author  : @M3
-- created : 2026-12-14T16:35:43.519828+00:00
-- url     : https://prove2.me/submissions/7d74e1dd-7e44-4dec-bece-993382fbc16d

import Mathlib
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond
import Definitions.hex_a8.hex_de.Def_FasterRandDD_Evolution
import Definitions.hex_af.hex_4f.Def_FasterRandDD_DD

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator
open FasterRandDD

open MeasureTheory Set NormedSpace RandomDimReduction.Channel
open scoped MatrixOrder ComplexOrder NNReal
namespace Mix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "A" => Matrix ι ι ℂ
open QAlgorithms (traceNorm)

lemma tn (x : A) : traceNorm x = (CFC.abs x).trace.re := by
  unfold traceNorm CFC.abs
  rw [CFC.sqrt_eq_real_sqrt _ (star_mul_self_nonneg x),cfcₙ_eq_cfc]
  rfl

lemma polar (x : A) :
    ∃ u : A, ‖u‖ ≤ 1 ∧ u * CFC.abs x = x ∧ star u * x = CFC.abs x := by
  let p := CFC.abs x
  let q := cfc (fun t : ℝ => t⁻¹) p
  have hp : IsSelfAdjoint p := .of_nonneg (CFC.abs_nonneg x)
  have hq : star q = q := by unfold q; rw [← cfc_star]; simp
  have sq : star x * x = p * p := (CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg x)).symm
  have cont (f : ℝ → ℝ) := p.finite_real_spectrum.continuousOn f
  have qp : q * p * p = p := by
    unfold q
    have e := cfc_mul (fun t : ℝ => t⁻¹) id p (cont _) (cont _)
    have f := cfc_mul (fun t : ℝ => t⁻¹ * id t) id p (cont _) (cont _)
    rw [cfc_id ℝ p hp] at e f
    rw [← e,← f]
    exact (cfc_congr (g := id) (fun t _ => by by_cases z : t = 0 <;> simp [z])).trans (cfc_id ℝ p hp)
  have unit : q*p ≤ 1 := by
    have e : q*p = cfc (fun t : ℝ => t⁻¹*id t) p := by
      rw [cfc_mul (fun t : ℝ => t⁻¹) id p (cont _) (cont _),cfc_id ℝ p hp]
    rw [e,← cfc_one ℝ p hp,cfc_le_iff _ _ p (cont _) (cont _) hp]
    intro t _
    change t⁻¹*t ≤ 1
    by_cases z : t = 0 <;> simp [z]
  have pq : p*q = q*p := by
    have e := cfc_mul (fun t : ℝ => t⁻¹) id p (cont _) (cont _)
    have f := cfc_mul id (fun t : ℝ => t⁻¹) p (cont _) (cont _)
    rw [cfc_id ℝ p hp] at e f
    unfold q
    rw [← f,← e]
    exact cfc_congr (fun t _ => mul_comm _ _)
  have ux : star (x*q) * x = p := by rw [star_mul,hq,mul_assoc,sq,← mul_assoc,qp]
  have uu : star (x*q) * (x*q) = q*p := by rw [← mul_assoc,ux,pq]
  refine ⟨x*q,?_,?_,ux⟩
  · have h := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg (x*q))).mpr
      (uu.le.trans unit)
    rw [CStarRing.norm_star_mul_self] at h
    nlinarith
  · apply sub_eq_zero.mp
    apply (CStarRing.star_mul_self_eq_zero_iff _).mp
    change star (x*q*p - x) * (x*q*p - x) = 0
    have e : star x * (x*q) = p := by simpa [hp.star_eq] using congrArg star ux
    rw [star_sub,star_mul,hp.star_eq,sub_mul,mul_sub,mul_sub,
      ← mul_assoc (star x),e,mul_assoc p,← mul_assoc (star (x*q)),uu,qp,
      mul_assoc p,ux,sq,sub_self]

omit [DecidableEq ι] in
lemma traceMono {x y : A} (h : x ≤ y) : x.trace.re ≤ y.trace.re :=
  (Complex.le_def.mp ((Matrix.tracePositiveLinearMap ι ℂ ℂ).monotone h)).1

lemma posTrace (x p : A) (hp : 0 ≤ p) : (x*p).trace.re ≤ ‖x‖ * p.trace.re := by
  let s := CFC.sqrt p
  have hs : star s = s := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg p)).star_eq
  have sq : s*s = p := CFC.sqrt_mul_sqrt_self _ hp
  have sa : IsSelfAdjoint (x + star x) := by change star _ = _; simp [add_comm]
  have h := traceMono (star_left_conjugate_le_conjugate sa.le_algebraMap_norm_self s)
  rw [hs,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,smul_mul_assoc,sq,
    Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul,
    Matrix.trace_mul_cycle,sq,mul_add,Matrix.trace_add,Complex.add_re] at h
  have eq : (p*star x).trace.re = (x*p).trace.re := by
    have e := congrArg Complex.re (Matrix.trace_conjTranspose (x*p))
    simpa [← Matrix.star_eq_conjTranspose,star_mul,(IsSelfAdjoint.of_nonneg hp).star_eq] using e
  rw [eq,Matrix.trace_mul_comm] at h
  have nn : 0 ≤ p.trace.re := by simpa using traceMono hp
  have b := norm_add_le x (star x)
  rw [norm_star] at b
  nlinarith [mul_le_mul_of_nonneg_right b nn]

lemma dualBound (x y : A) (hy : traceNorm y ≤ 1) : (x*y).trace.re ≤ ‖x‖ := by
  obtain ⟨u,hu,e,_⟩ := polar y
  rw [← e,← mul_assoc]
  rw [tn] at hy
  exact (posTrace _ _ (CFC.abs_nonneg y)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hy).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hu)))

lemma testBound (w a y b : A) (hw : ‖w‖ ≤ 1) (hy : traceNorm y ≤ 1) :
    (w*(a*y*bᴴ)).trace.re ≤ ‖a‖*‖b‖ := by
  rw [← mul_assoc,← mul_assoc,Matrix.trace_mul_cycle]
  apply (dualBound _ _ hy).trans
  apply (norm_mul_le _ _).trans
  rw [← Matrix.star_eq_conjTranspose,norm_star,mul_comm ‖a‖]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hw)) (norm_nonneg _)

variable {κ : Type} [Fintype κ] [Nonempty κ]
noncomputable def avg (f : κ → A) : A :=
  (Fintype.card κ : ℝ)⁻¹ • ∑ i, f i
lemma avgBound (f : κ → A) {r : ℝ} (h : ∀ i, ‖f i‖ ≤ r) : ‖avg f‖ ≤ r := by
  have hn : 0 < (Fintype.card κ : ℝ) := by positivity
  unfold avg
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ hn]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans
    (by simp))

lemma traceAvg (w : A) (f : κ → A) {r : ℝ} (h : ∀ i, (w*f i).trace.re ≤ r) :
    (w*avg f).trace.re ≤ r := by
  have hn : 0 < (Fintype.card κ : ℝ) := by positivity
  unfold avg
  rw [mul_smul_comm,Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul,
    inv_mul_le_iff₀ hn,Finset.mul_sum,Matrix.trace_sum,Complex.re_sum]
  exact (Finset.sum_le_sum (fun i _ => h i)).trans (by simp)

lemma mixBound (u : A) (d : κ → A) (y : A) (hu : ‖u‖ ≤ 1) (hy : traceNorm y ≤ 1)
    {r q : ℝ} (hd : ∀ i, ‖d i‖ ≤ r) (hq : ‖avg d‖ ≤ q) :
    traceNorm (avg (fun i => d i*y*(d i)ᴴ) + avg d*y*uᴴ + u*y*(avg d)ᴴ) ≤ r^2 + 2*q := by
  obtain ⟨v,hv,_,e⟩ := polar (avg (fun i => d i*y*(d i)ᴴ) + avg d*y*uᴴ + u*y*(avg d)ᴴ)
  rw [tn,← e,mul_add,mul_add,Matrix.trace_add,Matrix.trace_add,Complex.add_re,Complex.add_re]
  have h : ‖star v‖ ≤ 1 := by rwa [norm_star]
  have f := traceAvg (star v) (fun i => d i*y*(d i)ᴴ) (r := r^2) (fun i =>
    (testBound _ _ _ _ h hy).trans (by rw [sq]; exact mul_self_le_mul_self (norm_nonneg _) (hd i)))
  have l := (testBound (star v) (avg d) y u h hy).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hu).trans hq)
  have b := (testBound (star v) u y (avg d) h hy).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hu).trans hq)
  linarith only [f,l,b]
noncomputable def bath (s : Type) [DecidableEq s] [Fintype s] :
    A →⋆ₐ[ℂ] Matrix (s × ι) (s × ι) ℂ where
  toFun x := (1 : Matrix s s ℂ) ⊗ₖ x
  map_one' := one_kronecker_one
  map_zero' := by simp
  map_add' _ _ := kronecker_add _ _ _
  map_mul' x y := by rw [← mul_kronecker_mul,one_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,kronecker_smul,one_kronecker_one]
  map_star' x := by simp [Matrix.star_eq_conjTranspose,conjTranspose_kronecker]
lemma bn (s : Type) [Fintype s] [DecidableEq s] (x : A) :
    ‖(1 : Matrix s s ℂ) ⊗ₖ x‖ ≤ ‖x‖ :=
  NonUnitalStarAlgHom.norm_apply_le (bath s) x

lemma blockMul (a b : A) (y : Matrix (ι × ι) (ι × ι) ℂ) :
    stabilize (fun x => a*x*bᴴ) y =
    ((1 : A) ⊗ₖ a)*y*((1 : A) ⊗ₖ b)ᴴ := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [stabilize,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    Matrix.kroneckerMap_apply,Matrix.conjTranspose_apply,apply_ite (starRingEnd ℂ),mul_ite]
  apply Finset.sum_congr rfl
  intro x _
  congr 1

lemma expand (u : A) (d : κ → A) (y : A) :
    avg (fun i => (u+d i)*y*(u+d i)ᴴ) - u*y*uᴴ =
    avg (fun i => d i*y*(d i)ᴴ) + avg d*y*uᴴ + u*y*(avg d)ᴴ := by
  have n : (Fintype.card κ : ℝ) ≠ 0 := by positivity
  have c : avg (fun _ : κ => u*y*uᴴ) = u*y*uᴴ := by
    simp only [avg,Finset.sum_const,Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ n]
  unfold avg at *
  simp only [conjTranspose_add,conjTranspose_smul,star_trivial,conjTranspose_sum,add_mul,mul_add,
    smul_mul_assoc,mul_smul_comm,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,smul_add]
  rw [c]
  abel

omit [Nonempty κ] in
lemma stab (u : A) (d : κ → A) (y : Matrix (ι × ι) (ι × ι) ℂ) :
    stabilize (fun x => avg (fun i => conjChannel (u+d i) x) - conjChannel u x) y =
    avg (fun i => ((1 : A) ⊗ₖ (u+d i))*y*((1 : A) ⊗ₖ (u+d i))ᴴ) -
      ((1 : A) ⊗ₖ u)*y*((1 : A) ⊗ₖ u)ᴴ := by
  simp_rw [← blockMul]
  ext i j
  simp only [stabilize,conjChannel,avg,Matrix.sub_apply,Matrix.smul_apply,Matrix.sum_apply]

lemma diamondBound (u : A) (d : κ → A) (hu : ‖u‖ ≤ 1) {r q : ℝ}
    (hd : ∀ i, ‖d i‖ ≤ r) (hq : ‖avg d‖ ≤ q) :
    diamond (fun x => avg (fun i => conjChannel (u+d i) x) - conjChannel u x)
      ≤ ENNReal.ofReal (r^2 + 2*q) := by
  apply iSup_le
  intro y
  apply iSup_le
  intro hy
  apply ENNReal.ofReal_le_ofReal
  rw [stab]
  simp only [kronecker_add]
  let f := fun i => (1 : A) ⊗ₖ d i
  rw [expand ((1 : A) ⊗ₖ u) f y]
  have de : Classical.decEq ι = (inferInstance : DecidableEq ι) := Subsingleton.elim _ _
  rw [de] at hy ⊢
  apply mixBound _ f y ((bn ι u).trans hu) hy (fun i => (bn ι (d i)).trans (hd i))
  have e : avg f = (1 : A) ⊗ₖ avg d := by
    unfold avg f
    rw [kronecker_smul]
    congr 1
    ext i j
    simp [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.mul_sum]
  rw [e]
  exact (bn ι _).trans hq

end Mix
open scoped NNReal
namespace RIAProof
variable {H : Type} [Fintype H] [DecidableEq H]
local notation "A" => Matrix H H ℂ
variable {T : ℝ}
def Lip (T : ℝ) (f : ℝ → A) := ∃ k, LipschitzOnWith k f (Icc 0 T)

lemma Lip.prod {f g : ℝ → A} (hf : Lip T f) (hg : Lip T g) :
    Lip T (fun x => f x * g x) := by
  obtain ⟨k,h⟩ := hf
  obtain ⟨l,j⟩ := hg
  obtain ⟨b,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuousOn
  obtain ⟨c,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn j.continuousOn
  refine ⟨(b * l + k * c).toNNReal, lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro x hx y hy
  rw [show f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y by noncomm_ring]
  refine (norm_add_le _ _).trans ?_
  refine le_trans (add_le_add ((norm_mul_le _ _).trans (mul_le_mul (hb x hx)
    (lipschitzOnWith_iff_norm_sub_le.mp j hx hy) (norm_nonneg _) ((norm_nonneg _).trans (hb x hx))))
    ((norm_mul_le _ _).trans (mul_le_mul (lipschitzOnWith_iff_norm_sub_le.mp h hx hy)
      (hc y hy) (norm_nonneg _) (by positivity)))) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))
  exact le_of_eq (by ring)

lemma prim {f : ℝ → A} (ht : 0 ≤ T) (hi : IntervalIntegrable f volume 0 T)
    (b : ℝ) (hb : ∀ x ∈ Icc 0 T, ‖f x‖ ≤ b) : Lip T (ria f) := by
  refine ⟨b.toNNReal,lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro x hx y hy
  rw [← uIcc_of_le ht] at hx hy hb
  have e := intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc hy))
    (hi.mono_set (uIcc_subset_uIcc hy hx))
  unfold ria
  rw [← e,add_sub_cancel_left,Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun z hz => (hb z (uIcc_subset_uIcc hy hx (uIoc_subset_uIcc hz))).trans (Real.le_coe_toNNReal _))

lemma endpoint {f : ℝ → A} {C : ℝ} (ht : 0 ≤ T) (hc : 0 ≤ C) (hf : Lip T f)
    (hd : ∀ᵐ x : ℝ, x ∈ Icc 0 T → ∃ d, HasDerivAt f d x ∧ ‖d‖ ≤ C) :
    ‖f T - f 0‖ ≤ C * T := by
  by_cases hz : ‖f T - f 0‖ = 0
  · rw [hz]; positivity
  obtain ⟨L,hL,e⟩ := exists_dual_vector ℝ _ hz
  obtain ⟨k,hk⟩ := hf
  rw [← uIcc_of_le ht] at hk hd
  have ac := (L.lipschitz.comp_lipschitzOnWith hk).absolutelyContinuousOnInterval
  have eq := ac.integral_deriv_eq_sub
  simp only [Function.comp_apply, ← map_sub,e, RCLike.ofReal_real_eq_id, id_eq] at eq
  have bound : ‖∫ x in (0:ℝ)..T, deriv (L ∘ f) x‖ ≤ C * |T-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
    filter_upwards [hd] with x hx
    intro m
    obtain ⟨d,h,b⟩ := hx (uIoc_subset_uIcc m)
    rw [(L.hasFDerivAt.comp_hasDerivAt x h).deriv]
    simpa [hL] using (L.le_of_opNorm_le (le_of_eq hL) d).trans (by simpa using b : 1 * ‖d‖ ≤ C)
  simpa [eq,abs_of_nonneg ht] using bound

lemma unitBound : ‖(1 : A)‖ ≤ 1 := by
  have e := CStarRing.norm_star_mul_self (x := (1 : A))
  rw [star_one,one_mul] at e
  nlinarith

lemma isom {U : ℝ → A} {B : ℝ → A} (hU : Lip T U) (hu : U 0 = 1)
    (hs : ∀ x ∈ Icc 0 T, IsSelfAdjoint (B x))
    (hd : ∀ᵐ x : ℝ, x ∈ Icc 0 T → HasDerivAt U (-(Complex.I • (B x * U x))) x) :
    ∀ t ∈ Icc 0 T, ‖U t‖ ≤ 1 := by
  intro t h
  have hstar : Lip T (fun x => star (U x)) := by
    obtain ⟨k,hk⟩ := hU
    refine ⟨k,lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
    intro x hx y hy
    rw [← star_sub,norm_star]
    exact lipschitzOnWith_iff_norm_sub_le.mp hk hx hy
  obtain ⟨k,hk⟩ := hstar.prod hU
  have ac := (hk.mono (show uIcc 0 t ⊆ Icc 0 T by
    rw [uIcc_of_le h.1]; exact Icc_subset_Icc le_rfl h.2)).absolutelyContinuousOnInterval
  have hz : ∀ᵐ x : ℝ, x ∈ uIcc 0 t → HasDerivAt (fun u => star (U u) * U u) 0 x := by
    filter_upwards [hd] with x hx
    rw [uIcc_of_le h.1]
    intro m
    have m' : x ∈ Icc 0 T := ⟨m.1,m.2.trans h.2⟩
    have d := hx m'
    have a := d.star.mul d
    simpa only [Pi.mul_def, star_neg, star_smul,star_mul,(hs x m').star_eq,
      Complex.star_def,Complex.conj_I,neg_smul,neg_neg,smul_mul_assoc,mul_neg,
      mul_smul_comm,mul_assoc,add_neg_cancel] using a
  obtain ⟨c,hc⟩ := ac.const_of_ae_hasDerivAt_zero hz
  have e := (hc t right_mem_uIcc).trans (hc 0 left_mem_uIcc).symm
  simp only [hu,star_one,one_mul] at e
  have b : ‖star (U t) * U t‖ ≤ 1 := e ▸ unitBound
  rw [CStarRing.norm_star_mul_self] at b
  nlinarith

lemma backwards (P : A) (hp : IsSelfAdjoint P) (T : ℝ) :
    let W := fun x => freeEvol P (T-x)
    (∀ x : ℝ, ‖W x‖ ≤ 1) ∧ Lip T W ∧
    ∀ x : ℝ, HasDerivAt W (Complex.I • (W x * P)) x := by
  intro W
  have b (x : ℝ) : ‖W x‖ ≤ 1 := by
    have m : (-(Complex.I * ((T-x : ℝ) : ℂ))) ∈ skewAdjoint ℂ := by
      change star _ = -_
      simp [mul_comm]
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    have e : star (W x) * W x = 1 := (exp_mem_unitary_of_mem_skewAdjoint
      (hp.smul_mem_skewAdjoint m)).1
    have h : ‖star (W x) * W x‖ ≤ 1 := by rw [e]; exact unitBound
    rw [CStarRing.norm_star_mul_self] at h
    nlinarith
  have d (x : ℝ) : HasDerivAt W (Complex.I • (W x * P)) x := by
    have e : W = fun u => exp ((T-u) • ((-Complex.I) • P)) := by
      funext u
      simp only [W,freeEvol,← Complex.coe_smul,smul_smul,mul_neg,mul_comm]
    rw [e]
    simpa [Function.comp_def,neg_smul,mul_smul_comm] using
      (hasDerivAt_exp_smul_const ((-Complex.I) • P) (T-x)).scomp x
        ((hasDerivAt_id' x).const_sub T)
  refine ⟨b,⟨‖P‖₊,(convex_Icc (0:ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun x _ => (d x).hasDerivWithinAt) ?_⟩,d⟩
  intro x _
  change ‖Complex.I • (W x * P)‖ ≤ ‖P‖
  simpa [norm_smul] using (norm_mul_le (W x) P).trans
    (mul_le_mul_of_nonneg_right (b x) (norm_nonneg P))

lemma forward (P : A) (hp : IsSelfAdjoint P) (T : ℝ) :
    let W := fun x => freeEvol P x
    (∀ x : ℝ, ‖W x‖ ≤ 1) ∧ Lip T W ∧
    ∀ x : ℝ, HasDerivAt W (-(Complex.I • (P * W x))) x := by
  intro W
  have b (x : ℝ) : ‖W x‖ ≤ 1 := by
    have m : (-(Complex.I * ((x : ℝ) : ℂ))) ∈ skewAdjoint ℂ := by
      change star _ = -_
      simp [mul_comm]
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    have e : star (W x) * W x = 1 := (exp_mem_unitary_of_mem_skewAdjoint
      (hp.smul_mem_skewAdjoint m)).1
    have h : ‖star (W x) * W x‖ ≤ 1 := by rw [e]; exact unitBound
    rw [CStarRing.norm_star_mul_self] at h
    nlinarith
  have d (x : ℝ) : HasDerivAt W (-(Complex.I • (P * W x))) x := by
    have e : W = fun u => exp (u • ((-Complex.I) • P)) := by
      funext u
      simp only [W,freeEvol,← Complex.coe_smul,smul_smul,mul_neg,mul_comm]
    rw [e]
    simpa [smul_mul_assoc] using hasDerivAt_exp_smul_const' ((-Complex.I) • P) x
  refine ⟨b,⟨‖P‖₊,(convex_Icc (0:ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun x _ => (d x).hasDerivWithinAt) ?_⟩,d⟩
  intro x _
  change ‖-(Complex.I • (P * W x))‖ ≤ ‖P‖
  simpa [norm_smul] using (norm_mul_le P (W x)).trans
    (mul_le_mul_of_nonneg_left (b x) (norm_nonneg P))

lemma affine {f : ℝ → A} {C D : ℝ} (ht : 0 ≤ T) (hc : 0 ≤ C) (hd0 : 0 ≤ D) (hf : Lip T f)
    (hd : ∀ᵐ x : ℝ, x ∈ Icc 0 T → ∃ d, HasDerivAt f d x ∧ ‖d‖ ≤ C + D*x) :
    ‖f T - f 0‖ ≤ C * T + D * (T^2 / 2) := by
  by_cases hz : ‖f T - f 0‖ = 0
  · rw [hz]; positivity
  obtain ⟨L,hL,e⟩ := exists_dual_vector ℝ _ hz
  obtain ⟨k,hk⟩ := hf
  rw [← uIcc_of_le ht] at hk
  have ac := (L.lipschitz.comp_lipschitzOnWith hk).absolutelyContinuousOnInterval
  have eq := ac.integral_deriv_eq_sub
  simp only [Function.comp_apply, ← map_sub,e, RCLike.ofReal_real_eq_id, id_eq] at eq
  have hi : IntervalIntegrable (fun x => D*x) volume 0 T := by
    exact (continuous_const.mul continuous_id').intervalIntegrable _ _
  have bound := intervalIntegral.integral_mono_ae_restrict ht ac.intervalIntegrable_deriv
    (intervalIntegrable_const (c := C) |>.add hi) (by
      filter_upwards [ae_restrict_of_ae hd,ae_restrict_mem measurableSet_Icc] with x hx m
      · obtain ⟨d,h,b⟩ := hx m
        rw [(L.hasFDerivAt.comp_hasDerivAt x h).deriv]
        exact (le_abs_self _).trans ((L.le_of_opNorm_le (le_of_eq hL) d).trans
          (by simpa using b : 1 * ‖d‖ ≤ C + D*x)))
  rw [eq, intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id] at bound
  simpa [smul_eq_mul,mul_comm] using bound

lemma sandwich (w a u : A) {C : ℝ} (hw : ‖w‖ ≤ 1) (ha : ‖a‖ ≤ C) (hu : ‖u‖ ≤ 1) :
    ‖w * (a * u)‖ ≤ C := by
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans
  rw [one_mul]
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans
    (by simpa using ha))

lemma diffD (w p v u : A) :
    (Complex.I • (w*p))*u + w * (-(Complex.I • ((p+v)*u))) =
    -(Complex.I • (w*(v*u))) := by
  simp only [mul_add,add_mul,mul_neg,smul_add,mul_smul_comm,smul_mul_assoc,mul_assoc]
  abel
end RIAProof
open RIAProof


namespace Pulse
open RIAProof
open scoped NNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "A" => Matrix ι ι ℂ

lemma join {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) {u v : ℝ → A}
    (hu : Lip a u) (hv : ∃ l, LipschitzOnWith l v (Icc a b)) (eq : u a = v a) :
    Lip b (fun x => if x ≤ a then u x else v x) := by
  obtain ⟨k,hk⟩ := hu
  obtain ⟨l,hl⟩ := hv
  let c := max k l
  have h := lipschitzOnWith_iff_norm_sub_le.mp (hk.weaken (show k ≤ c from le_max_left _ _))
  have g := lipschitzOnWith_iff_norm_sub_le.mp (hl.weaken (show l ≤ c from le_max_right _ _))
  have cross (x y : ℝ) (hx : x ∈ Icc 0 a) (hy : y ∈ Icc a b) :
      ‖u x - v y‖ ≤ (c:ℝ)*‖x-y‖ := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (u a) _).trans
    have e := g (show a ∈ Icc a b from ⟨le_rfl,hb⟩) hy
    rw [← eq] at e
    apply (add_le_add (h hx (show a ∈ Icc 0 a from ⟨ha,le_rfl⟩)) e).trans
    rw [← mul_add,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hx.2),abs_of_nonpos (sub_nonpos.mpr hy.1),
      abs_of_nonpos (sub_nonpos.mpr (hx.2.trans hy.1))]
    exact le_of_eq (by ring)
  refine ⟨c,lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro x hx y hy
  split_ifs with p q q
  · exact h ⟨hx.1,p⟩ ⟨hy.1,q⟩
  · exact cross x y ⟨hx.1,p⟩ ⟨(not_le.mp q).le,hy.2⟩
  · rw [norm_sub_rev,norm_sub_rev x]
    exact cross y x ⟨hy.1,q⟩ ⟨(not_le.mp p).le,hx.2⟩
  · exact g ⟨(not_le.mp p).le,hx.2⟩ ⟨(not_le.mp q).le,hy.2⟩

lemma path (p : A) (v : ℝ → A) (τ : ℝ) (ht : 0 ≤ τ)
    (F : ℕ → A) (hs : ∀ i, IsSelfAdjoint (F i))
    (hc : ∀ i : ℕ, ∀ t ∈ Ioo ((i:ℝ)*τ) (((i:ℝ)+1)*τ), p+v t = F i)
    (n : ℕ) :
    ∃ U : ℝ → A, Lip (n*τ) U ∧ U 0 = 1 ∧
      (∀ᵐ x : ℝ, x ∈ Icc 0 (n*τ) → HasDerivAt U (-(Complex.I • ((p+v x)*U x))) x) ∧
      U (n*τ) = (List.ofFn (fun i : Fin n => freeEvol (F i.val) τ)).reverse.prod := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    refine ⟨fun _ => 1,⟨0,(LipschitzWith.const _).lipschitzOnWith⟩,rfl,?_,by simp⟩
    filter_upwards [volume.ae_ne (0:ℝ)] with x hx
    intro m
    exact (hx (le_antisymm m.2 m.1)).elim
  | succ n ih =>
    obtain ⟨U,ul,u0,ud,ue⟩ := ih
    let a := (n:ℝ)*τ
    let R := fun x => freeEvol (F n) (x-a) * U a
    have ha : 0 ≤ a := by unfold a; positivity
    have hb : a ≤ a+τ := by linarith
    have eq : R a = U a := by simp [R,freeEvol]
    have dr (x : ℝ) : HasDerivAt R (-(Complex.I • (F n * R x))) x := by
      have d := (forward (F n) (hs n) τ).2.2 (x-a)
      simpa [Function.comp_def,R,smul_mul_assoc,mul_assoc] using
        ((d.scomp x ((hasDerivAt_id' x).sub_const a)).mul_const (U a))
    have rl : ∃ l, LipschitzOnWith l R (Icc a (a+τ)) := by
      have c : ContinuousOn R (Icc a (a+τ)) := fun x _ => (dr x).continuousAt.continuousWithinAt
      obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn c
      refine ⟨(‖F n‖*M).toNNReal,(convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (fun x _ => (dr x).hasDerivWithinAt) ?_⟩
      intro x hx
      change ‖-(Complex.I • (F n * R x))‖ ≤ ((‖F n‖*M).toNNReal:ℝ)
      rw [norm_neg,norm_smul,Complex.norm_I,one_mul]
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (hM x hx)
        (norm_nonneg _)).trans (Real.le_coe_toNNReal _))
    rw [Nat.cast_succ,add_mul,one_mul]
    refine ⟨fun x => if x ≤ a then U x else R x,join ha hb ul rl eq.symm,
      by simpa [ha] using u0,?_,?_⟩
    · filter_upwards [ud,volume.ae_ne a,volume.ae_ne (a+τ)] with x dx xa xb
      intro m
      rcases lt_or_gt_of_ne xa with l|l
      · rw [if_pos l.le]
        apply (dx ⟨m.1,l.le⟩).congr_of_eventuallyEq
        filter_upwards [gt_mem_nhds l] with y hy using if_pos (le_of_lt hy)
      · rw [if_neg (not_le.mpr l),hc n x ⟨l,by rw [add_mul,one_mul]; exact lt_of_le_of_ne m.2 xb⟩]
        apply (dr x).congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds l] with y hy using if_neg (not_le.mpr hy)
    · have e : (if a+τ ≤ a then U (a+τ) else R (a+τ)) = R (a+τ) := by
        split
        · rw [show a+τ = a by linarith,eq]
        · rfl
      change (if a+τ ≤ a then U (a+τ) else R (a+τ)) = _
      rw [e,List.ofFn_succ',List.concat_eq_append,List.reverse_append,List.prod_append]
      simp only [R,add_sub_cancel_left,List.reverse_singleton,List.prod_singleton,Fin.val_last,
        Fin.val_castSucc]
      rw [show U a = _ from ue]
end Pulse
theorem meanError {H : Type} [Fintype H] [DecidableEq H]
    (H0 : Matrix H H ℂ) (hH0 : IsSelfAdjoint H0)
    (V : ℝ → Matrix H H ℂ) (T : ℝ) (hT : 0 ≤ T)
    (hVsa : ∀ t ∈ Set.Icc (0 : ℝ) T, IsSelfAdjoint (V t))
    (J : ℝ)
    (hJ : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖V t‖ ≤ J)
    (M : Matrix H H ℂ →L[ℂ] Matrix H H ℂ)
    (mc : ∀ x, ‖M x‖ ≤ ‖x‖)
    (kill : ∀ t, M (freeEvol H0 (T-t) * (V t * freeEvol H0 t)) = 0)
    (U : ℝ → Matrix H H ℂ) (ul : Lip T U) (u0 : U 0 = 1)
    (ud : ∀ᵐ x : ℝ, x ∈ Icc 0 T → HasDerivAt U (-(Complex.I • ((H0 + V x)*U x))) x) :
    ‖M (U T - freeEvol H0 T)‖ ≤ 0*T + J*J*(T^2/2) := by
  let B := fun t => H0 + V t
  have jc := (norm_nonneg _).trans (hJ 0 ⟨le_rfl,hT⟩)
  have ub := isom (B := B) ul u0 (fun t ht => hH0.add (hVsa t ht)) ud
  obtain ⟨wb,wl,wd⟩ := backwards H0 hH0 T
  let W := fun x => freeEvol H0 (T-x)
  let E := freeEvol H0
  have ez : E 0 = 1 := by simp [E,freeEvol]
  have err (t : ℝ) (m : t ∈ Icc 0 T) : ‖U t - E t‖ ≤ J*t := by
    obtain ⟨bw,lw,dw⟩ := backwards H0 hH0 t
    have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl m.2
    have ltU : Lip t U := by
      obtain ⟨k,h⟩ := ul
      exact ⟨k,h.mono sub⟩
    have b := endpoint m.1 jc (lw.prod ltU) (by
      filter_upwards [ud] with x dx
      intro hx
      refine ⟨-(Complex.I • (freeEvol H0 (t-x) * (V x * U x))), ?_, ?_⟩
      · rw [← diffD _ H0]
        exact (dw x).mul (dx (sub hx))
      · rw [norm_neg,norm_smul,Complex.norm_I,one_mul]
        exact sandwich _ _ _ (bw x) (hJ x (sub hx)) (ub x (sub hx)))
    simpa only [sub_self,sub_zero,u0,mul_one,show freeEvol H0 0 = 1 from ez,one_mul] using b
  have lip : Lip T (fun t => M (W t * U t)) := by
    obtain ⟨k,hk⟩ := wl.prod ul
    exact ⟨_,M.lipschitz.comp_lipschitzOnWith hk⟩
  have z := affine hT le_rfl (mul_nonneg jc jc) lip (by
    filter_upwards [ud] with x dx
    intro hx
    refine ⟨M (-(Complex.I • (W x * (V x * U x)))), ?_, ?_⟩
    · rw [← diffD _ H0]
      exact (M.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x ((wd x).mul (dx hx))
    · rw [map_neg,map_smul,norm_neg,norm_smul,Complex.norm_I,one_mul,
        ← sub_zero (M _),← kill x,← map_sub,← mul_sub,← mul_sub,zero_add]
      apply (mc _).trans
      apply (norm_mul_le _ _).trans
      apply (mul_le_mul_of_nonneg_right (wb x) (norm_nonneg _)).trans
      rw [one_mul,mul_assoc]
      exact (norm_mul_le _ _).trans (mul_le_mul (hJ x hx) (err x hx) (norm_nonneg _) jc))
  rw [map_sub]
  simpa only [W,sub_self,sub_zero,u0,mul_one,show freeEvol H0 0 = 1 from ez,one_mul] using z
namespace Mix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
local notation "A" => Matrix ι ι ℂ
noncomputable def act (g x : A) := g*x*gᴴ
lemma usmall {g : A} (h : gᴴ*g=1) : ‖g‖ ≤ 1 := by
  have b : ‖star g * g‖ ≤ 1 := by rw [Matrix.star_eq_conjTranspose,h]; exact unitBound
  rw [CStarRing.norm_star_mul_self] at b
  nlinarith

lemma conjugate {p x g : A} (h : g*gᴴ=1) (h' : gᴴ*g=1) (hc : Commute p g) (t : ℝ) :
    g * freeEvol (p+x) t * gᴴ = freeEvol (p+act g x) t := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let u : Aˣ := ⟨g,gᴴ,h,h'⟩
  have e := NormedSpace.exp_units_conj u ((-(Complex.I * (t : ℂ))) • (p+x))
  change NormedSpace.exp (g * _ * gᴴ) = g * _ * gᴴ at e
  unfold freeEvol
  rw [← e,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,← hc.eq,mul_assoc p,h,mul_one]
  rfl

lemma actN {g : A} (h : gᴴ*g=1) (x : A) : ‖act g x‖ ≤ ‖x‖ := by
  have b := usmall h
  have c : ‖gᴴ‖ ≤ 1 := by rw [← Matrix.star_eq_conjTranspose,norm_star]; exact b
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul (norm_mul_le _ _) c (norm_nonneg _) (by positivity)).trans
  rw [mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) b

lemma actM {g : A} (h : gᴴ*g=1) (x y : A) : act g (x*y) = act g x * act g y := by
  simp only [act,mul_assoc,← mul_assoc gᴴ g,h,one_mul]

noncomputable def tw (g : κ → A) : A →L[ℂ] A where
  toFun x := avg (fun i => act (g i) x)
  map_add' x y := by simp [avg,act,mul_add,add_mul,Finset.sum_add_distrib,smul_add]
  map_smul' c x := by
    simp only [avg,act,mul_smul_comm,smul_mul_assoc,← Finset.smul_sum,RingHom.id_apply]
    exact smul_comm _ _ _
  cont := by unfold avg act; fun_prop

lemma through (g : κ → A) (h : ∀ i, (g i)ᴴ*g i=1) (x y z : A)
    (hx : ∀ i, act (g i) x = x) (hz : ∀ i, act (g i) z = z) :
    tw g (x*(y*z)) = x*(tw g y*z) := by
  change avg (fun i => act (g i) (x*(y*z))) = x*(avg (fun i => act (g i) y)*z)
  simp only [actM (h _),hx,hz,avg,mul_smul_comm,smul_mul_assoc,Finset.mul_sum,Finset.sum_mul]

lemma invariant (g : κ → A) (a : κ) (e : κ ≃ κ) (he : ∀ i, g (e i) = g i * g a)
    (x : A) : tw g (act (g a) x) = tw g x := by
  change avg (fun i => act (g i) (act (g a) x)) = avg (fun i => act (g i) x)
  unfold avg
  rw [← Equiv.sum_comp e (fun i => act (g i) x)]
  simp only [he,act,conjTranspose_mul,mul_assoc]
end Mix
open Mix
theorem solution {s b : Type} [Fintype s] [DecidableEq s] [Fintype b] [DecidableEq b]
    (H0 HSB : Matrix (s × b) (s × b) ℂ) (hH0 : H0.IsHermitian) (hHSB : HSB.IsHermitian)
    (G : Finset (Matrix s s ℂ)) (hGne : G.Nonempty)
    (hGu : ∀ g ∈ G, g ∈ Matrix.unitaryGroup s ℂ)
    (hGmul : ∀ g ∈ G, ∀ h ∈ G, g * h ∈ G)
    (hGcomm : ∀ g ∈ G, Commute (liftSys b g) H0)
    (L : ℕ) (hL : 1 ≤ L) (gs : Fin L → Matrix s s ℂ) (hgs : ∀ ℓ, gs ℓ ∈ G)
    (hdec : ∑ ℓ, liftSys b (gs ℓ) * HSB * (liftSys b (gs ℓ))ᴴ = 0)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    let T : ℝ := L * τ
    let J := ‖HSB‖
    let β := ‖H0‖
    let D := ddPropagator H0 HSB gs (fun _ => τ)
    let U0 := freeEvol H0 T
    RandomDimReduction.Channel.diamond
        (fun ρ => randChannel (fun g : G => (g : Matrix s s ℂ)) D ρ - conjChannel U0 ρ) ≤
      ENNReal.ofReal (‖D - U0‖ ^ 2 + J ^ 2 * T ^ 2 * (1 + T / 2 * (2 * β + J))) := by
  intro T J β D U0
  let : Nonempty ↥G := hGne.to_subtype
  let g := fun a : G => liftSys b a.val
  have left (a : G) : g a * (g a)ᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp (hGu _ a.property)
    rw [Matrix.star_eq_conjTranspose] at h
    unfold g liftSys
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,h,one_mul,one_kronecker_one]
  have right (a : G) : (g a)ᴴ * g a = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp (hGu _ a.property)
    rw [Matrix.star_eq_conjTranspose] at h
    unfold g liftSys
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,h,one_mul,one_kronecker_one]
  have fixed (t : ℝ) (a : G) : act (g a) (freeEvol H0 t) = freeEvol H0 t := by
    simpa [act] using conjugate (x := 0) (left a) (right a) (hGcomm _ a.property).symm t
  have inv (a : G) : tw g (act (g a) HSB) = tw g HSB := by
    let f : ↥G → ↥G := fun i => ⟨i.val*a.val,hGmul _ i.property _ a.property⟩
    have inj : Function.Injective f := by
      intro i j h
      have eq : i.val*a.val = j.val*a.val := congrArg Subtype.val h
      have u := Matrix.mem_unitaryGroup_iff.mp (hGu _ a.property)
      apply Subtype.ext
      simpa only [mul_assoc,u,mul_one] using congrArg (fun x => x * star a.val) eq
    apply invariant g a (Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)) _ HSB
    intro i
    change liftSys b (i.val*a.val) = liftSys b i.val * liftSys b a.val
    unfold liftSys
    rw [← mul_kronecker_mul,one_mul]
  let p : Fin L → ↥G := fun i => ⟨gs i,hgs i⟩
  have zero : tw g HSB = 0 := by
    change ∑ i, act (g (p i)) HSB = 0 at hdec
    have h := congrArg (tw g) hdec
    simp only [map_sum,inv,Finset.sum_const,Finset.card_univ,Fintype.card_fin,map_zero] at h
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_eq_zero] at h
    exact h.resolve_left (by positivity)
  let pulse := fun i : ℕ => p ⟨i % L,Nat.mod_lt i hL⟩
  let V := fun t : ℝ => act (g (pulse ⌊t/τ⌋₊)) HSB
  let F := fun i => H0 + act (g (pulse i)) HSB
  have sa (a : G) : IsSelfAdjoint (act (g a) HSB) := by
    unfold IsSelfAdjoint act
    rw [Matrix.star_eq_conjTranspose,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,hHSB.eq,mul_assoc]
  have hs (i : ℕ) : IsSelfAdjoint (F i) := hH0.isSelfAdjoint.add (sa _)
  have cells (i : ℕ) (t : ℝ) (m : t ∈ Ioo ((i:ℝ)*τ) (((i:ℝ)+1)*τ)) :
      H0 + V t = F i := by
    have hp : 0 < τ := by linarith [m.1,m.2]
    have e : ⌊t / τ⌋₊ = i := (Nat.floor_eq_iff
      (div_nonneg (le_trans (by positivity) m.1.le) hτ)).mpr
        ⟨(le_div_iff₀ hp).mpr m.1.le,(div_lt_iff₀ hp).mpr m.2⟩
    simp only [V,F,e]
  obtain ⟨U,ul,u0,ud,ue⟩ := Pulse.path H0 V τ hτ F hs cells L
  have eD : U T = D := by
    unfold T
    rw [ue]
    unfold D ddPropagator
    congr 2
    apply congrArg List.ofFn
    funext i
    have eq : pulse i.val = p i := by simp [pulse,Nat.mod_eq_of_lt i.isLt]
    change freeEvol (F i.val) τ = g (p i) * freeEvol (H0+HSB) τ * (g (p i))ᴴ
    unfold F
    rw [eq,conjugate (left _) (right _) (hGcomm _ (p i).property).symm]
  have ht : 0 ≤ T := by unfold T; positivity
  have kill (t : ℝ) : tw g (freeEvol H0 (T-t) * (V t * freeEvol H0 t)) = 0 := by
    rw [through g right _ _ _ (fixed _) (fixed _)]
    unfold V
    rw [inv,zero,zero_mul,mul_zero]
  have bound := meanError H0 hH0.isSelfAdjoint V T ht (fun _ _ => sa _) J
    (fun _ _ => actN (right _) _) (tw g) (fun x => avgBound (fun i => act (g i) x)
      (fun i => actN (right i) _)) kill U ul u0 ud
  rw [eD] at bound
  let d := fun i => act (g i) (D-U0)
  have eq (i : G) : U0 + d i = act (g i) D := by
    have h : act (g i) U0 = U0 := fixed T i
    unfold d act
    unfold act at h
    rw [mul_sub,sub_mul,h,add_sub_cancel]
  have result := diamondBound U0 d ((forward H0 hH0.isSelfAdjoint T).1 T)
    (fun i => actN (right i) (D-U0)) (q := 0*T+J*J*(T^2/2)) bound
  simp_rw [eq] at result
  have ch (ρ) : randChannel (fun a : G => a.val) D ρ =
      avg (fun i => conjChannel (act (g i) D) ρ) := by
    unfold avg
    rw [← Complex.coe_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
    rfl
  simp_rw [ch]
  apply result.trans
  apply ENNReal.ofReal_le_ofReal
  have nj : 0 ≤ J := norm_nonneg _
  have nb : 0 ≤ β := norm_nonneg _
  have extra : 0 ≤ J^2*T^2*(T/2*(2*β+J)) := by positivity
  linarith only [extra]
