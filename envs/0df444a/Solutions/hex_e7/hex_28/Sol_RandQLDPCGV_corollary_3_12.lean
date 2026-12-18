-- Prove2me | solution 1 for RandQLDPCGV.corollary_3_12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:13:26.409955+00:00
-- url     : https://prove2.me/submissions/760f4574-bb09-44fe-a8bc-b601a4f60d17

import Mathlib
import Definitions.hex_80.hex_5d.Def_RandQLDPCGV_Concat
import Definitions.hex_63.hex_a4.Def_RandQLDPCGV_Quantum
import Definitions.hex_23.hex_8e.Def_RandQLDPCGV_Channels
import Theorems.hex_4b.hex_9f.Thm_RandQLDPCGV_corollary_3_9
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open RandQLDPCGV
open Matrix

namespace C312

variable {p : ℕ} [hp : Fact p.Prime]

theorem p_pos : 0 < p := hp.out.pos

instance : NeZero p := ⟨hp.out.ne_zero⟩

theorem omega_prim : IsPrimitiveRoot (omega p) p := by
  unfold omega
  exact Complex.isPrimitiveRoot_exp p hp.out.ne_zero

theorem omega_pow_p : omega p ^ p = 1 := (omega_prim (p := p)).pow_eq_one

noncomputable def chi (a : ZMod p) : ℂ := omega p ^ a.val

theorem chi_add (a b : ZMod p) : chi (a + b) = chi a * chi b := by
  unfold chi
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) p, pow_add, pow_mul, omega_pow_p, one_pow, mul_one]

theorem chi_zero : chi (0 : ZMod p) = 1 := by unfold chi; simp

theorem chi_norm (a : ZMod p) : ‖chi a‖ = 1 := by
  unfold chi
  rw [norm_pow]
  have : ‖omega p‖ = 1 := (omega_prim (p := p)).norm'_eq_one hp.out.ne_zero
  rw [this, one_pow]

theorem chi_neg (a : ZMod p) : chi (-a) = star (chi a) := by
  have h1 : chi (-a) * chi a = 1 := by rw [← chi_add, neg_add_cancel, chi_zero]
  have h2 : star (chi a) * chi a = 1 := by
    rw [Complex.star_def, Complex.conj_mul', chi_norm]; simp
  have hne : chi a ≠ 0 := by
    intro h; have := chi_norm a; rw [h, norm_zero] at this; exact zero_ne_one this
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

theorem sum_chi (c : ZMod p) : ∑ a : ZMod p, chi (a * c) = if c = 0 then (p : ℂ) else 0 := by
  split_ifs with hc
  · subst hc; simp [chi_zero, ZMod.card]
  · have hbij : ∑ a : ZMod p, chi (a * c) = ∑ a : ZMod p, chi a :=
      Fintype.sum_equiv ((Equiv.mulRight₀ c hc)) _ _ (fun a => rfl)
    rw [hbij]
    unfold chi
    have key : ∀ m : ℕ, ∑ a : ZMod (m + 1), omega (m + 1) ^ a.val =
        ∑ i ∈ Finset.range (m + 1), omega (m + 1) ^ i := fun m =>
      Fin.sum_univ_eq_sum_range (fun i => omega (m + 1) ^ i) (m + 1)
    have : ∑ a : ZMod p, omega p ^ a.val = ∑ i ∈ Finset.range p, omega p ^ i := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
      subst hm
      exact key m
    rw [this]
    exact (omega_prim (p := p)).geom_sum_eq_zero hp.out.one_lt

theorem ph_norm (a b : ZMod p) : ‖pauliPhase p a b‖ = 1 := by
  unfold pauliPhase
  split_ifs
  · rw [norm_pow, Complex.norm_I, one_pow]
  · simp

theorem pauli1_apply (u : ZMod p × ZMod p) (y x : ZMod p) :
    pauli1 u y x = if y = x + u.1 then pauliPhase p u.1 u.2 * chi (u.2 * x) else 0 := rfl

theorem star_mul_self_eq_one (z : ℂ) (h : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, Complex.conj_mul', h]; simp

theorem pauli1_unitary (u : ZMod p × ZMod p) : (pauli1 u)ᴴ * pauli1 u = 1 := by
  ext x x'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, pauli1_apply]
  rw [Finset.sum_eq_single (x + u.1)]
  · simp only [if_true]
    by_cases hx : x = x'
    · subst hx
      simp only [if_true]
      have h1 := star_mul_self_eq_one _ (ph_norm u.1 u.2)
      have h2 := star_mul_self_eq_one _ (chi_norm (u.2 * x))
      rw [star_mul']
      linear_combination (star (chi (u.2 * x)) * chi (u.2 * x)) * h1 + h2
    · rw [if_neg (fun h => hx (add_right_cancel h)), if_neg hx, mul_zero]
  · intro y _ hy
    rw [if_neg hy]; simp
  · simp

theorem pauli1_comm (u v : ZMod p × ZMod p) :
    pauli1 u * pauli1 v = chi (u.2 * v.1 - v.2 * u.1) • (pauli1 v * pauli1 u) := by
  ext y x
  rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, smul_eq_mul]
  simp only [pauli1_apply]
  rw [Finset.sum_eq_single (x + v.1), Finset.sum_eq_single (x + u.1)]
  · simp only [if_true]
    by_cases hy : y = x + v.1 + u.1
    · have hy' : y = x + u.1 + v.1 := by rw [hy]; ring
      rw [if_pos hy, if_pos hy']
      have e1 : chi (u.2 * (x + v.1)) = chi (u.2 * x) * chi (u.2 * v.1) := by rw [← chi_add]; ring_nf
      have e2 : chi (v.2 * (x + u.1)) = chi (v.2 * x) * chi (v.2 * u.1) := by rw [← chi_add]; ring_nf
      have e3 : chi (u.2 * v.1) = chi (u.2 * v.1 - v.2 * u.1) * chi (v.2 * u.1) := by rw [← chi_add]; ring_nf
      rw [e1, e2, e3]
      ring
    · have hy' : ¬ y = x + u.1 + v.1 := by intro h; apply hy; rw [h]; ring
      rw [if_neg hy, if_neg hy']; simp
  · intro z _ hz; rw [if_neg hz]; simp
  · simp
  · intro z _ hz; rw [if_neg hz]; simp
  · simp

theorem pauli1_conj (v w : ZMod p × ZMod p) :
    (pauli1 v)ᴴ * pauli1 w * pauli1 v = chi (w.2 * v.1 - v.2 * w.1) • pauli1 w := by
  rw [Matrix.mul_assoc, pauli1_comm w v, Matrix.mul_smul, ← Matrix.mul_assoc, pauli1_unitary, Matrix.one_mul]

theorem trace_pauli_mul (a : ZMod p × ZMod p) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ((pauli1 a)ᴴ * K).trace = ∑ x : ZMod p, star (pauliPhase p a.1 a.2 * chi (a.2 * x)) * K (x + a.1) x := by
  unfold Matrix.trace
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Matrix.diag_apply, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, pauli1_apply]
  rw [Finset.sum_eq_single (x + a.1)]
  · simp
  · intro y _ hy; rw [if_neg hy]; simp
  · simp

theorem pauli_expand (K : Matrix (ZMod p) (ZMod p) ℂ) :
    K = ∑ a : ZMod p × ZMod p, pauliCoeff K a • pauli1 a := by
  ext y' x'
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, pauliCoeff, trace_pauli_mul, pauli1_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (y' - x')]
  · have hy : y' = x' + (y' - x') := by ring
    simp only [if_pos hy]
    have e : ∀ a2 : ZMod p, (p : ℂ)⁻¹ * (∑ x : ZMod p, star (pauliPhase p (y' - x') a2 * chi (a2 * x)) *
        K (x + (y' - x')) x) * (pauliPhase p (y' - x') a2 * chi (a2 * x')) =
        (p : ℂ)⁻¹ * ∑ x : ZMod p, chi (a2 * (x' - x)) * K (x + (y' - x')) x := by
      intro a2
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have h1 := star_mul_self_eq_one _ (ph_norm (y' - x') a2)
      have h2 : star (chi (a2 * x)) * chi (a2 * x') = chi (a2 * (x' - x)) := by
        rw [← chi_neg, ← chi_add]; ring_nf
      rw [star_mul']
      calc star (pauliPhase p (y' - x') a2) * star (chi (a2 * x)) * K (x + (y' - x')) x *
            (pauliPhase p (y' - x') a2 * chi (a2 * x'))
          = (star (pauliPhase p (y' - x') a2) * pauliPhase p (y' - x') a2) *
            (star (chi (a2 * x)) * chi (a2 * x')) * K (x + (y' - x')) x := by ring
        _ = chi (a2 * (x' - x)) * K (x + (y' - x')) x := by rw [h1, h2, one_mul]
    simp_rw [e]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_chi]
    rw [Finset.sum_eq_single x']
    · simp only [sub_self, if_true]
      have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      rw [show x' + (y' - x') = y' by ring]
      field_simp
    · intro x _ hx
      rw [if_neg (sub_ne_zero.mpr (Ne.symm hx)), zero_mul]
    · simp
  · intro a1 _ ha1
    apply Finset.sum_eq_zero
    intro a2 _
    rw [if_neg]
    · simp
    · intro h; apply ha1; rw [h]; ring
  · simp

section Tensor
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def tprod (F : ι → Matrix (ZMod p) (ZMod p) ℂ) : Matrix (ι → ZMod p) (ι → ZMod p) ℂ :=
  fun y x => ∏ i, F i (y i) (x i)

theorem tprod_mul (F G : ι → Matrix (ZMod p) (ZMod p) ℂ) :
    tprod F * tprod G = tprod (fun i => F i * G i) := by
  ext y x
  simp only [Matrix.mul_apply, tprod]
  rw [Fintype.prod_sum (fun i z => F i (y i) z * G i z (x i))]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.prod_mul_distrib]

theorem tprod_conjTranspose (F : ι → Matrix (ZMod p) (ZMod p) ℂ) :
    (tprod F)ᴴ = tprod (fun i => (F i)ᴴ) := by
  ext y x
  simp only [Matrix.conjTranspose_apply, tprod, star_prod]

theorem tprod_one : tprod (fun _ : ι => (1 : Matrix (ZMod p) (ZMod p) ℂ)) = 1 := by
  ext y x
  simp only [tprod, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra hcon; push Not at hcon; exact h (funext hcon)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem tprod_smul (c : ι → ℂ) (F : ι → Matrix (ZMod p) (ZMod p) ℂ) :
    tprod (fun i => c i • F i) = (∏ i, c i) • tprod F := by
  ext y x
  simp only [tprod, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

theorem tprod_sum {A : Type} [Fintype A] (g : ι → A → ℂ) (P : A → Matrix (ZMod p) (ZMod p) ℂ) :
    tprod (fun i => ∑ a, g i a • P a) = ∑ w : ι → A, (∏ i, g i (w i)) • tprod (fun i => P (w i)) := by
  ext y x
  simp only [tprod, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Fintype.prod_sum (fun i a => g i a * P a (y i) (x i))]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Finset.prod_mul_distrib]

theorem pauliMat_eq (u : QV p ι) : pauliMat u = tprod (fun i => pauli1 (u i)) := rfl

theorem pauliMat_unitary (u : QV p ι) : (pauliMat u)ᴴ * pauliMat u = 1 := by
  rw [pauliMat_eq, tprod_conjTranspose, tprod_mul]
  simp_rw [pauli1_unitary]
  exact tprod_one

theorem chi_sum (s : Finset ι) (f : ι → ZMod p) : ∏ i ∈ s, chi (f i) = chi (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [chi_zero]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, chi_add]

theorem pauliMat_conj (v w : QV p ι) :
    (pauliMat v)ᴴ * pauliMat w * pauliMat v = chi (symp v w) • pauliMat w := by
  rw [pauliMat_eq, pauliMat_eq, tprod_conjTranspose, tprod_mul, tprod_mul]
  simp_rw [pauli1_conj]
  rw [tprod_smul, chi_sum]
  congr 2
  simp only [symp, LinearMap.mk₂_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem pauliMat_unitary' (u : QV p ι) : pauliMat u * (pauliMat u)ᴴ = 1 :=
  mul_eq_one_comm.mp (pauliMat_unitary u)

theorem pauliMat_comm (v w : QV p ι) :
    pauliMat w * pauliMat v = chi (symp v w) • (pauliMat v * pauliMat w) := by
  have h := pauliMat_conj v w
  have : pauliMat v * ((pauliMat v)ᴴ * pauliMat w * pauliMat v) = pauliMat w * pauliMat v := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pauliMat_unitary', Matrix.one_mul]
  rw [← this, h, Matrix.mul_smul]

theorem unitary_inner (M : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) (hM : Mᴴ * M = 1)
    (x y : EuclideanSpace ℂ (ι → ZMod p)) :
    inner ℂ (Matrix.toEuclideanLin M x) (Matrix.toEuclideanLin M y) = inner ℂ x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  show (M *ᵥ WithLp.ofLp y) ⬝ᵥ star (M *ᵥ WithLp.ofLp x) = WithLp.ofLp y ⬝ᵥ star (WithLp.ofLp x)
  rw [Matrix.star_mulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hM,
    Matrix.one_mulVec, dotProduct_comm]

/-- The isometry of `ℂ^{F_p^N}` given by `P(v)`. -/
noncomputable def Uv (v : QV p ι) :
    EuclideanSpace ℂ (ι → ZMod p) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι → ZMod p) :=
  LinearIsometryEquiv.ofSurjective
    (LinearMap.isometryOfInner (Matrix.toEuclideanLin (pauliMat v)) (unitary_inner _ (pauliMat_unitary v)))
    (by
      intro y
      refine ⟨Matrix.toEuclideanLin (pauliMat v)ᴴ y, ?_⟩
      show WithLp.toLp 2 (pauliMat v *ᵥ WithLp.ofLp (WithLp.toLp 2 ((pauliMat v)ᴴ *ᵥ WithLp.ofLp y))) = y
      rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, pauliMat_unitary', Matrix.one_mulVec, WithLp.toLp_ofLp])

theorem toE_mul (A B : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) :
    Matrix.toEuclideanLin (A * B) = Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B := by
  apply LinearMap.ext; intro x
  show WithLp.toLp 2 ((A * B) *ᵥ WithLp.ofLp x) = WithLp.toLp 2 (A *ᵥ WithLp.ofLp (WithLp.toLp 2 (B *ᵥ WithLp.ofLp x)))
  rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

theorem toE_smul (c : ℂ) (A : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) :
    Matrix.toEuclideanLin (c • A) = c • Matrix.toEuclideanLin A := map_smul _ c A

theorem Uv_apply (v : QV p ι) (x : EuclideanSpace ℂ (ι → ZMod p)) :
    Uv v x = Matrix.toEuclideanLin (pauliMat v) x := rfl

theorem Uv_symm_apply (v : QV p ι) (y : EuclideanSpace ℂ (ι → ZMod p)) :
    (Uv v).symm y = Matrix.toEuclideanLin (pauliMat v)ᴴ y := by
  apply (Uv v).injective
  rw [LinearIsometryEquiv.apply_symm_apply, Uv_apply]
  show y = WithLp.toLp 2 (pauliMat v *ᵥ WithLp.ofLp (WithLp.toLp 2 ((pauliMat v)ᴴ *ᵥ WithLp.ofLp y)))
  rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, pauliMat_unitary', Matrix.one_mulVec, WithLp.toLp_ofLp]

theorem mem_shifted {t : ℕ} (u : Fin t → QV p ι) (s : Fin t → ZMod p)
    (ψ : EuclideanSpace ℂ (ι → ZMod p)) :
    ψ ∈ shiftedCode u s ↔ ∀ j, Matrix.toEuclideanLin (pauliMat (u j)) ψ = chi (s j) • ψ := by
  unfold shiftedCode
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]
  rfl

theorem shifted_map {t : ℕ} (u : Fin t → QV p ι) (s : Fin t → ZMod p) (v : QV p ι) :
    (shiftedCode u s).map ((Uv v).toLinearEquiv : EuclideanSpace ℂ (ι → ZMod p) →ₗ[ℂ] _) =
      shiftedCode u (s + syndrome u v) := by
  ext φ
  rw [Submodule.mem_map, mem_shifted]
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    rw [mem_shifted] at hψ
    intro j
    have hc := pauliMat_comm v (u j)
    show Matrix.toEuclideanLin (pauliMat (u j)) (Matrix.toEuclideanLin (pauliMat v) ψ) =
      chi ((s + syndrome u v) j) • Matrix.toEuclideanLin (pauliMat v) ψ
    rw [← LinearMap.comp_apply, ← toE_mul, hc, toE_smul, toE_mul, LinearMap.smul_apply, LinearMap.comp_apply,
      hψ j, map_smul, smul_smul, Pi.add_apply, chi_add]
    rw [mul_comm]
    rfl
  · intro hφ
    refine ⟨(Uv v).symm φ, ?_, by simp⟩
    rw [mem_shifted]
    intro j
    rw [Uv_symm_apply]
    set χ := chi (symp v (u j)) with hχ
    have h1 : (pauliMat v)ᴴ * pauliMat (u j) = χ • (pauliMat (u j) * (pauliMat v)ᴴ) := by
      have := congrArg (fun M => M * (pauliMat v)ᴴ) (pauliMat_conj v (u j))
      rw [Matrix.mul_assoc ((pauliMat v)ᴴ * pauliMat (u j)), pauliMat_unitary', Matrix.mul_one,
        Matrix.smul_mul] at this
      exact this
    have hχ1 : star χ * χ = 1 := star_mul_self_eq_one _ (chi_norm _)
    have h2 : pauliMat (u j) * (pauliMat v)ᴴ = star χ • ((pauliMat v)ᴴ * pauliMat (u j)) := by
      rw [h1, smul_smul, hχ1, one_smul]
    have hφj := hφ j
    show Matrix.toEuclideanLin (pauliMat (u j)) (Matrix.toEuclideanLin (pauliMat v)ᴴ φ) =
      chi (s j) • Matrix.toEuclideanLin (pauliMat v)ᴴ φ
    rw [← LinearMap.comp_apply, ← toE_mul, h2, toE_smul, toE_mul, LinearMap.smul_apply, LinearMap.comp_apply,
      hφj, map_smul, smul_smul]
    have : syndrome u v j = symp v (u j) := rfl
    rw [Pi.add_apply, chi_add, this, ← hχ]
    congr 1
    calc star χ * (chi (s j) * χ) = chi (s j) * (star χ * χ) := by ring
      _ = chi (s j) := by rw [hχ1, mul_one]

/-- The orthogonal projector matrix onto a subspace. -/
noncomputable def projMat (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod p))) :
    Matrix (ι → ZMod p) (ι → ZMod p) ℂ :=
  Matrix.toEuclideanLin.symm (C.starProjection : EuclideanSpace ℂ (ι → ZMod p) →ₗ[ℂ] _)

theorem codeState_eq (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod p))) :
    codeState C = ((Module.finrank ℂ C : ℂ)⁻¹) • projMat C := rfl

theorem projMat_shift {t : ℕ} (u : Fin t → QV p ι) (s : Fin t → ZMod p) (v : QV p ι) :
    projMat (shiftedCode u (s + syndrome u v)) = pauliMat v * projMat (shiftedCode u s) * (pauliMat v)ᴴ := by
  rw [← shifted_map u s v]
  unfold projMat
  apply Matrix.toEuclideanLin.injective
  rw [LinearEquiv.apply_symm_apply, toE_mul, toE_mul, LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [Submodule.starProjection_map_apply (Uv v) (shiftedCode u s) x, Uv_symm_apply]
  rfl

theorem finrank_shift {t : ℕ} (u : Fin t → QV p ι) (s : Fin t → ZMod p) (v : QV p ι) :
    Module.finrank ℂ (shiftedCode u (s + syndrome u v)) = Module.finrank ℂ (shiftedCode u s) := by
  rw [← shifted_map u s v, LinearEquiv.finrank_map_eq]

theorem codeState_shift {t : ℕ} (u : Fin t → QV p ι) (v : QV p ι) :
    codeState (shiftedCode u (syndrome u v)) = pauliMat v * codeState (shiftedCode u 0) * (pauliMat v)ᴴ := by
  have h := projMat_shift u 0 v
  rw [zero_add] at h
  rw [codeState_eq, codeState_eq, h]
  have hf := finrank_shift u 0 v
  rw [zero_add] at hf
  rw [hf, Matrix.mul_smul, Matrix.smul_mul]

end Tensor

section Twirl

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem char_orth (d : QV p ι) :
    ∑ v : QV p ι, chi (symp v d) = if d = 0 then (p : ℂ) ^ (2 * Fintype.card ι) else 0 := by
  have h1 : ∀ v : QV p ι, chi (symp v d) = ∏ i, chi ((v i).1 * (d i).2 - (v i).2 * (d i).1) := by
    intro v
    rw [chi_sum]
    rfl
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i (a : ZMod p × ZMod p) => chi (a.1 * (d i).2 - a.2 * (d i).1))]
  have h2 : ∀ i, ∑ a : ZMod p × ZMod p, chi (a.1 * (d i).2 - a.2 * (d i).1) =
      if d i = 0 then (p : ℂ) ^ 2 else 0 := by
    intro i
    rw [Fintype.sum_prod_type]
    have e : ∀ a1 a2 : ZMod p, chi (a1 * (d i).2 - a2 * (d i).1) = chi (a1 * (d i).2) * chi (a2 * (-(d i).1)) := by
      intro a1 a2; rw [← chi_add]; ring_nf
    simp_rw [e, ← Finset.mul_sum, ← Finset.sum_mul, sum_chi]
    by_cases h : d i = 0
    · rw [if_pos h]
      have h1' : (d i).2 = 0 := by rw [h]; rfl
      have h2' : -(d i).1 = 0 := by rw [h]; simp
      rw [if_pos h1', if_pos h2']; ring
    · rw [if_neg h]
      by_cases h1' : (d i).2 = 0
      · have h2' : ¬ -(d i).1 = 0 := by
          intro hh; apply h; ext
          · simpa using hh
          · simpa using h1'
        rw [if_neg h2', mul_zero]
      · rw [if_neg h1', zero_mul]
  simp_rw [h2]
  by_cases hd : d = 0
  · rw [if_pos hd]
    simp only [hd, Pi.zero_apply, if_true, Finset.prod_const, Finset.card_univ]
    rw [← pow_mul]
  · rw [if_neg hd]
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hd (funext hcon)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi])

theorem tK_expand {κ : Type} [Fintype κ] (K : κ → Matrix (ZMod p) (ZMod p) ℂ) (f : ι → κ) :
    tensorKraus (ι := ι) K f =
      ∑ w : QV p ι, (∏ i, pauliCoeff (K (f i)) (w i)) • pauliMat w := by
  have : tensorKraus (ι := ι) K f = tprod (fun i => K (f i)) := rfl
  rw [this]
  conv_lhs => rw [show (fun i => K (f i)) = fun i => ∑ a, pauliCoeff (K (f i)) a • pauli1 a from
    funext (fun i => pauli_expand (K (f i)))]
  rw [tprod_sum]
  rfl

theorem conj_tK {κ : Type} [Fintype κ] (K : κ → Matrix (ZMod p) (ZMod p) ℂ) (f : ι → κ) (v : QV p ι) :
    (pauliMat v)ᴴ * tensorKraus (ι := ι) K f * pauliMat v =
      ∑ w : QV p ι, ((∏ i, pauliCoeff (K (f i)) (w i)) * chi (symp v w)) • pauliMat w := by
  rw [tK_expand, Matrix.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul, pauliMat_conj, smul_smul]

theorem trace_term {t : ℕ} {κ β : Type} [Fintype κ] [Fintype β] (u : Fin t → QV p ι)
    (K : κ → Matrix (ZMod p) (ZMod p) ℂ)
    (B : β → Matrix (ι → ZMod p) (ι → ZMod p) ℂ) (v : QV p ι) (i : β)
    (f : ι → κ) :
    (codeState (shiftedCode u (syndrome u v)) *
        ((pauliMat v * B i * (pauliMat v)ᴴ) * tensorKraus (ι := ι) K f)).trace =
      ∑ w : QV p ι, ((∏ j, pauliCoeff (K (f j)) (w j)) *
        (codeState (shiftedCode u 0) * B i * pauliMat w).trace) * chi (symp v w) := by
  rw [codeState_shift]
  have hu : (pauliMat v)ᴴ * pauliMat v = 1 := pauliMat_unitary v
  have e1 : pauliMat v * codeState (shiftedCode u 0) * (pauliMat v)ᴴ *
      (pauliMat v * B i * (pauliMat v)ᴴ * tensorKraus (ι := ι) K f) =
      pauliMat v * (codeState (shiftedCode u 0) * B i * ((pauliMat v)ᴴ * tensorKraus (ι := ι) K f)) := by
    calc pauliMat v * codeState (shiftedCode u 0) * (pauliMat v)ᴴ *
          (pauliMat v * B i * (pauliMat v)ᴴ * tensorKraus (ι := ι) K f)
        = pauliMat v * codeState (shiftedCode u 0) * ((pauliMat v)ᴴ * pauliMat v) * B i *
          (pauliMat v)ᴴ * tensorKraus (ι := ι) K f := by
          simp only [Matrix.mul_assoc]
      _ = pauliMat v * (codeState (shiftedCode u 0) * B i * ((pauliMat v)ᴴ * tensorKraus (ι := ι) K f)) := by
          rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [e1, Matrix.trace_mul_comm]
  have e2 : codeState (shiftedCode u 0) * B i * ((pauliMat v)ᴴ * tensorKraus (ι := ι) K f) * pauliMat v =
      codeState (shiftedCode u 0) * B i * ((pauliMat v)ᴴ * tensorKraus (ι := ι) K f * pauliMat v) := by
    simp only [Matrix.mul_assoc]
  rw [e2, conj_tK, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem sum_sq_char (a : QV p ι → ℂ) :
    ∑ v : QV p ι, ‖∑ w, a w * chi (symp v w)‖ ^ 2 = (p : ℝ) ^ (2 * Fintype.card ι) * ∑ w, ‖a w‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hsq : ∀ z : ℂ, ((‖z‖ : ℝ) : ℂ) ^ 2 = star z * z := fun z => by
    rw [Complex.star_def, Complex.conj_mul']
  simp_rw [hsq]
  have hexp : ∀ v : QV p ι, star (∑ w, a w * chi (symp v w)) * (∑ w, a w * chi (symp v w)) =
      ∑ w, ∑ w', star (a w) * a w' * chi (symp v (w' - w)) := by
    intro v
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun w' _ => ?_))
    rw [star_mul', ← chi_neg, map_sub, sub_eq_add_neg, chi_add]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun w _ => Finset.sum_comm)]
  have e : ∀ w w' : QV p ι, ∑ v : QV p ι, star (a w) * a w' * chi (symp v (w' - w)) =
      star (a w) * a w' * (if w' - w = 0 then (p : ℂ) ^ (2 * Fintype.card ι) else 0) := by
    intro w w'
    rw [← Finset.mul_sum, char_orth]
  simp_rw [e]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Finset.sum_eq_single w]
  · rw [sub_self, if_pos rfl]; ring
  · intro w' _ hw'; rw [if_neg (sub_ne_zero.mpr hw'), mul_zero]
  · simp

/-- Lemma 3.11 (Hamada's twirl), for an arbitrary finite qudit set and Kraus index types. -/
theorem lemma311 {t : ℕ} {κ β : Type} [Fintype κ] [Fintype β] (u : Fin t → QV p ι)
    (K : κ → Matrix (ZMod p) (ZMod p) ℂ)
    (B : β → Matrix (ι → ZMod p) (ι → ZMod p) ℂ) :
    (∑ v : QV p ι, entFidelity (codeState (shiftedCode u (syndrome u v)))
        (composeKraus (fun i => pauliMat v * B i * (pauliMat v)ᴴ)
          (tensorKraus (ι := ι) K))) / (p : ℝ) ^ (2 * Fintype.card ι) =
      entFidelity (codeState (shiftedCode u 0))
        (composeKraus B (tensorKraus (ι := ι) (pauliPartKraus K))) := by
  classical
  set σ0 := codeState (shiftedCode u 0) with hσ0
  set τ : β → QV p ι → ℂ := fun i w => (σ0 * B i * pauliMat w).trace with hτ
  set c : (ι → κ) → QV p ι → ℂ := fun f w => ∏ j, pauliCoeff (K (f j)) (w j) with hc
  have hpos : (0 : ℝ) < (p : ℝ) ^ (2 * Fintype.card ι) := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have hL : ∀ v : QV p ι, entFidelity (codeState (shiftedCode u (syndrome u v)))
      (composeKraus (fun i => pauliMat v * B i * (pauliMat v)ᴴ) (tensorKraus (ι := ι) K)) =
      ∑ x : β × (ι → κ), ‖∑ w, (c x.2 w * τ x.1 w) * chi (symp v w)‖ ^ 2 := by
    intro v
    unfold entFidelity composeKraus
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [trace_term u K B v x.1 x.2]
  simp_rw [hL]
  rw [Finset.sum_comm]
  simp_rw [sum_sq_char]
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hpos.ne']
  have hR : ∀ x : β × QV p ι,
      ‖(σ0 * composeKraus B (tensorKraus (ι := ι) (pauliPartKraus K)) x).trace‖ ^ 2 =
      (∏ j, pauliPart K (x.2 j)) * ‖τ x.1 x.2‖ ^ 2 := by
    intro x
    have htk : tensorKraus (ι := ι) (pauliPartKraus K) x.2 =
        (∏ j, ((Real.sqrt (pauliPart K (x.2 j)) : ℝ) : ℂ)) • pauliMat x.2 := by
      have : tensorKraus (ι := ι) (pauliPartKraus K) x.2 =
          tprod (fun j => ((Real.sqrt (pauliPart K (x.2 j)) : ℝ) : ℂ) • pauli1 (x.2 j)) := rfl
      rw [this, tprod_smul]
      rfl
    unfold composeKraus
    rw [htk, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul, mul_pow, norm_prod]
    congr 1
    · rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      have h0 : 0 ≤ pauliPart K (x.2 j) := Finset.sum_nonneg (fun _ _ => by positivity)
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h0]
    · simp only [hτ, Matrix.mul_assoc]
  unfold entFidelity
  simp_rw [hR]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have e1 : ∀ f : ι → κ, ∑ w : QV p ι, ‖c f w * τ i w‖ ^ 2 =
      ∑ w : QV p ι, (∏ j, ‖pauliCoeff (K (f j)) (w j)‖ ^ 2) * ‖τ i w‖ ^ 2 := by
    intro f
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [norm_mul, mul_pow, hc]
    simp only [norm_prod, Finset.prod_pow]
  simp_rw [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [← Finset.sum_mul]
  congr 1
  unfold pauliPart
  rw [Fintype.prod_sum (fun j κ => ‖pauliCoeff (K κ) (w j)‖ ^ 2)]

end Twirl

end C312

namespace C312

variable {p : ℕ} [hp : Fact p.Prime]

instance fact_one_lt : Fact (1 < p) := ⟨hp.out.one_lt⟩

section Algebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The phase in the multiplication rule `P(a) P(b) = μ P(a + b)`. -/
noncomputable def mu1 (a b : ZMod p × ZMod p) : ℂ :=
  pauliPhase p a.1 a.2 * pauliPhase p b.1 b.2 * star (pauliPhase p (a + b).1 (a + b).2) * chi (a.2 * b.1)

theorem mu1_norm (a b : ZMod p × ZMod p) : ‖mu1 a b‖ = 1 := by
  unfold mu1
  rw [norm_mul, norm_mul, norm_mul, norm_star, ph_norm, ph_norm, ph_norm, chi_norm]
  norm_num

theorem pauli1_mul (a b : ZMod p × ZMod p) : pauli1 a * pauli1 b = mu1 a b • pauli1 (a + b) := by
  ext y x
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [pauli1_apply]
  rw [Finset.sum_eq_single (x + b.1)]
  · simp only [if_true]
    by_cases hy : y = x + b.1 + a.1
    · have hy' : y = x + (a + b).1 := by rw [hy, Prod.fst_add]; ring
      rw [if_pos hy, if_pos hy']
      have h1 := star_mul_self_eq_one _ (ph_norm (a + b).1 (a + b).2)
      have e1 : chi (a.2 * (x + b.1)) * chi (b.2 * x) = chi ((a + b).2 * x) * chi (a.2 * b.1) := by
        rw [← chi_add, ← chi_add, Prod.snd_add]; ring_nf
      unfold mu1
      calc pauliPhase p a.1 a.2 * chi (a.2 * (x + b.1)) * (pauliPhase p b.1 b.2 * chi (b.2 * x))
          = pauliPhase p a.1 a.2 * pauliPhase p b.1 b.2 * (chi (a.2 * (x + b.1)) * chi (b.2 * x)) := by ring
        _ = pauliPhase p a.1 a.2 * pauliPhase p b.1 b.2 *
              (star (pauliPhase p (a + b).1 (a + b).2) * pauliPhase p (a + b).1 (a + b).2) *
              (chi ((a + b).2 * x) * chi (a.2 * b.1)) := by rw [h1, e1, mul_one]
        _ = _ := by ring
    · have hy' : ¬ y = x + (a + b).1 := by intro h; apply hy; rw [h, Prod.fst_add]; ring
      rw [if_neg hy, if_neg hy']; simp
  · intro z _ hz; rw [if_neg hz]; simp
  · simp

/-- The phase of the `N`-qudit multiplication rule. -/
noncomputable def muN (v w : QV p ι) : ℂ := ∏ i, mu1 (v i) (w i)

theorem muN_norm (v w : QV p ι) : ‖muN v w‖ = 1 := by
  unfold muN; rw [norm_prod]; exact Finset.prod_eq_one (fun i _ => mu1_norm _ _)

theorem muN_ne_zero (v w : QV p ι) : muN v w ≠ 0 := by
  intro h; have := muN_norm v w; rw [h, norm_zero] at this; exact zero_ne_one this

theorem pauliMat_mul (v w : QV p ι) : pauliMat v * pauliMat w = muN v w • pauliMat (v + w) := by
  rw [pauliMat_eq, pauliMat_eq, tprod_mul]
  simp_rw [pauli1_mul]
  rw [tprod_smul]
  rfl

theorem pauliPhase_zero : pauliPhase p 0 0 = 1 := by
  unfold pauliPhase; split_ifs <;> simp

theorem pauli1_zero : pauli1 (0 : ZMod p × ZMod p) = 1 := by
  ext y x
  rw [pauli1_apply, Matrix.one_apply]
  simp [pauliPhase_zero, chi_zero]

theorem pauliMat_zero : pauliMat (0 : QV p ι) = 1 := by
  rw [pauliMat_eq]
  simp_rw [Pi.zero_apply, pauli1_zero]
  exact tprod_one

theorem pauli1_pow_apply (a : ZMod p × ZMod p) (k : ℕ) (y x : ZMod p) :
    (pauli1 a ^ k) y x = if y = x + (k : ZMod p) * a.1 then
      pauliPhase p a.1 a.2 ^ k * chi (a.2 * ((k : ZMod p) * x + ((k.choose 2 : ℕ) : ZMod p) * a.1))
      else 0 := by
  induction k generalizing x y with
  | zero =>
    simp [Matrix.one_apply, chi_zero]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_eq_single (x + a.1)]
    · rw [ih, pauli1_apply]
      simp only [if_true]
      by_cases hy : y = x + a.1 + (k : ZMod p) * a.1
      · have hy' : y = x + ((k + 1 : ℕ) : ZMod p) * a.1 := by rw [hy]; push_cast; ring
        rw [if_pos hy, if_pos hy']
        have hc : ((k + 1).choose 2 : ℕ) = k.choose 2 + k := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right]; ring
        rw [hc, pow_succ]
        have e : chi (a.2 * ((k : ZMod p) * (x + a.1) + ((k.choose 2 : ℕ) : ZMod p) * a.1)) * chi (a.2 * x) =
            chi (a.2 * (((k + 1 : ℕ) : ZMod p) * x + ((k.choose 2 + k : ℕ) : ZMod p) * a.1)) := by
          rw [← chi_add]; congr 1; push_cast; ring
        rw [← e]; ring
      · have hy' : ¬ y = x + ((k + 1 : ℕ) : ZMod p) * a.1 := by
          intro h; apply hy; rw [h]; push_cast; ring
        rw [if_neg hy, if_neg hy']; simp
    · intro z _ hz; rw [pauli1_apply, if_neg hz]; simp
    · simp

theorem omega_two : omega 2 = -1 := by
  have h : IsPrimitiveRoot (omega 2) 2 := by
    unfold omega
    exact Complex.isPrimitiveRoot_exp 2 (by norm_num)
  exact h.eq_neg_one_of_two_right

theorem pauli1_pow_p (a : ZMod p × ZMod p) : pauli1 a ^ p = 1 := by
  ext y x
  rw [pauli1_pow_apply, Matrix.one_apply]
  simp only [ZMod.natCast_self, zero_mul, add_zero, zero_add]
  split_ifs with h
  · rcases hp.out.eq_two_or_odd' with h2 | hodd
    · subst h2
      have hph : pauliPhase 2 a.1 a.2 = Complex.I ^ (a.1.val * a.2.val) := by
        unfold pauliPhase; rw [if_pos rfl]
      rw [hph, Nat.choose_self, Nat.cast_one, one_mul]
      unfold chi
      rw [omega_two, ZMod.val_mul, ← neg_one_pow_eq_pow_mod_two, ← pow_mul, pow_mul',
        Complex.I_sq, mul_comm a.2.val a.1.val, ← mul_pow]
      norm_num
    · have hne : p ≠ 2 := by
        intro h2; subst h2; exact (Nat.not_even_iff_odd.mpr hodd) even_two
      have hph : pauliPhase p a.1 a.2 = 1 := by unfold pauliPhase; rw [if_neg hne]
      have hlt : 2 < p := lt_of_le_of_ne hp.out.two_le (Ne.symm hne)
      have hc : ((p.choose 2 : ℕ) : ZMod p) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact hp.out.dvd_choose_self (by norm_num) hlt
      rw [hph, one_pow, hc, zero_mul, mul_zero, chi_zero, one_mul]
  · rfl

theorem tprod_pow (F : ι → Matrix (ZMod p) (ZMod p) ℂ) (k : ℕ) :
    tprod F ^ k = tprod (fun i => F i ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact tprod_one.symm
  | succ k ih => rw [pow_succ, ih, tprod_mul]; simp_rw [← pow_succ]

theorem pauliMat_pow_p (u : QV p ι) : pauliMat u ^ p = 1 := by
  rw [pauliMat_eq, tprod_pow]
  simp_rw [pauli1_pow_p]
  exact tprod_one

theorem toE_one : Matrix.toEuclideanLin (1 : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) = LinearMap.id := by
  apply LinearMap.ext; intro x
  show WithLp.toLp 2 ((1 : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) *ᵥ WithLp.ofLp x) = x
  rw [Matrix.one_mulVec, WithLp.toLp_ofLp]

end Algebra

section Spec
variable {n : Type} [Fintype n] [DecidableEq n]

/-- Spectral projector of a matrix `M` with `M^p = 1` onto the `ω^a`-eigenspace. -/
noncomputable def specProj (M : Matrix n n ℂ) (a : ZMod p) : Matrix n n ℂ :=
  (p : ℂ)⁻¹ • ∑ b : ZMod p, chi (-(a * b)) • M ^ b.val

theorem pow_mod_p (M : Matrix n n ℂ) (hM : M ^ p = 1) (k : ℕ) : M ^ k = M ^ (k % p) := by
  conv_lhs => rw [← Nat.mod_add_div k p, pow_add, pow_mul, hM, one_pow, mul_one]

theorem pow_val_succ (M : Matrix n n ℂ) (hM : M ^ p = 1) (b : ZMod p) :
    M * M ^ b.val = M ^ (b + 1).val := by
  rw [← pow_succ', pow_mod_p M hM (b.val + 1), ZMod.val_add, ZMod.val_one]

theorem mul_specProj (M : Matrix n n ℂ) (hM : M ^ p = 1) (a : ZMod p) :
    M * specProj M a = chi a • specProj M a := by
  unfold specProj
  rw [Matrix.mul_smul, smul_comm (chi a)]
  congr 1
  rw [Finset.mul_sum, Finset.smul_sum]
  simp_rw [Matrix.mul_smul, pow_val_succ M hM]
  refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ (fun b => ?_)
  simp only [Equiv.coe_addRight]
  rw [smul_smul, ← chi_add]
  congr 2
  ring

theorem sum_specProj (M : Matrix n n ℂ) : ∑ a : ZMod p, specProj M a = 1 := by
  unfold specProj
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have h : ∀ b : ZMod p, ∑ a : ZMod p, chi (-(a * b)) = if b = 0 then (p : ℂ) else 0 := by
    intro b
    have : ∀ a : ZMod p, -(a * b) = a * (-b) := fun a => by ring
    simp_rw [this]
    rw [sum_chi]
    simp [neg_eq_zero]
  simp_rw [h]
  rw [Finset.sum_eq_single 0]
  · rw [if_pos rfl, ZMod.val_zero, pow_zero, smul_smul]
    have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    rw [inv_mul_cancel₀ hpne, one_smul]
  · intro b _ hb; rw [if_neg hb, zero_smul]
  · simp

theorem specProj_comm (M A : Matrix n n ℂ) (h : A * M = M * A) (a : ZMod p) :
    A * specProj M a = specProj M a * A := by
  unfold specProj
  rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  exact (Commute.pow_right h b.val).eq

end Spec

section Struct
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem chi_inj {a b : ZMod p} (h : chi a = chi b) : a = b := by
  unfold chi at h
  exact ZMod.val_injective p ((omega_prim (p := p)).pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h)

theorem shifted_ortho {t : ℕ} (u : Fin t → QV p ι) {s s' : Fin t → ZMod p} (hss : s ≠ s') :
    shiftedCode u s ⟂ shiftedCode u s' := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro ψ hψ φ hφ
  obtain ⟨j, hj⟩ : ∃ j, s j ≠ s' j := Function.ne_iff.mp hss
  rw [mem_shifted] at hψ hφ
  have h1 := unitary_inner (pauliMat (u j)) (pauliMat_unitary (u j)) ψ φ
  rw [hψ j, hφ j, inner_smul_left, inner_smul_right, ← Complex.star_def, ← chi_neg, ← mul_assoc,
    ← chi_add] at h1
  by_contra hne
  have h2 : chi (-s j + s' j) = 1 := by
    have h3 : (chi (-s j + s' j) - 1) * inner ℂ ψ φ = 0 := by rw [sub_mul, one_mul, h1, sub_self]
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact sub_eq_zero.mp h4
    · exact absurd h4 hne
  rw [← chi_zero (p := p)] at h2
  have h5 := chi_inj h2
  apply hj
  have : s' j = s j := by
    have := congrArg (fun x => x + s j) h5
    simp only [zero_add] at this
    rw [← this]; ring
  exact this.symm

theorem shifted_orthogonalFamily {t : ℕ} (u : Fin t → QV p ι) :
    OrthogonalFamily ℂ (fun s => shiftedCode u s) (fun s => (shiftedCode u s).subtypeₗᵢ) :=
  orthogonalFamily_iff_pairwise.mpr (fun _ _ h => shifted_ortho u h)

theorem iSup_shifted_eq_top {t : ℕ} (u : Fin t → QV p ι)
    (hc : ∀ i j, pauliMat (u i) * pauliMat (u j) = pauliMat (u j) * pauliMat (u i)) :
    ⨆ s, shiftedCode u s = ⊤ := by
  classical
  let W : Finset (Fin t) → (Fin t → ZMod p) → Submodule ℂ (EuclideanSpace ℂ (ι → ZMod p)) :=
    fun S σ => ⨅ j ∈ S, LinearMap.ker (Matrix.toEuclideanLin (pauliMat (u j)) - chi (σ j) • LinearMap.id)
  have memW : ∀ S σ ψ, ψ ∈ W S σ ↔ ∀ j ∈ S, Matrix.toEuclideanLin (pauliMat (u j)) ψ = chi (σ j) • ψ := by
    intro S σ ψ
    simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero]
  have key : ∀ S : Finset (Fin t), ⨆ σ, W S σ = ⊤ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      apply eq_top_iff.mpr
      intro ψ _
      apply Submodule.mem_iSup_of_mem 0
      rw [memW]; intro j hj; simp at hj
    | insert j S hj ih =>
      apply eq_top_iff.mpr
      rw [← ih]
      apply iSup_le
      intro σ ψ hψ
      rw [memW] at hψ
      have hsum : ψ = ∑ a : ZMod p, Matrix.toEuclideanLin (specProj (pauliMat (u j)) a) ψ := by
        rw [← LinearMap.sum_apply, ← map_sum, sum_specProj, toE_one, LinearMap.id_apply]
      rw [hsum]
      apply Submodule.sum_mem
      intro a _
      apply Submodule.mem_iSup_of_mem (Function.update σ j a)
      rw [memW]
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · rw [← LinearMap.comp_apply, ← toE_mul, mul_specProj _ (pauliMat_pow_p _), toE_smul,
          LinearMap.smul_apply, Function.update_self]
      · have hij : i ≠ j := fun h => hj (h ▸ hiS)
        rw [← LinearMap.comp_apply, ← toE_mul, specProj_comm _ _ (hc i j), toE_mul, LinearMap.comp_apply,
          hψ i hiS, map_smul, Function.update_of_ne hij]
  have hW : ∀ σ, W Finset.univ σ = shiftedCode u σ := by
    intro σ; ext ψ; rw [memW, mem_shifted]; simp
  rw [← key Finset.univ]
  simp_rw [hW]

theorem toE_projMat (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod p))) (x : EuclideanSpace ℂ (ι → ZMod p)) :
    Matrix.toEuclideanLin (projMat C) x = C.starProjection x := by
  unfold projMat; rw [LinearEquiv.apply_symm_apply]; rfl

theorem projMat_mem (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod p))) (x : EuclideanSpace ℂ (ι → ZMod p)) :
    Matrix.toEuclideanLin (projMat C) x ∈ C := by
  rw [toE_projMat]; exact C.starProjection_apply_mem x

theorem projMat_fix (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod p))) {x : EuclideanSpace ℂ (ι → ZMod p)}
    (hx : x ∈ C) : Matrix.toEuclideanLin (projMat C) x = x := by
  rw [toE_projMat]; exact Submodule.starProjection_eq_self_iff.mpr hx

theorem projMat_mul_self (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod p))) :
    projMat C * projMat C = projMat C := by
  apply Matrix.toEuclideanLin.injective
  rw [toE_mul]; apply LinearMap.ext; intro x
  rw [LinearMap.comp_apply, projMat_fix C (projMat_mem C x)]

theorem projMat_conjTranspose (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod p))) :
    (projMat C)ᴴ = projMat C := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  unfold projMat; rw [LinearEquiv.apply_symm_apply]
  exact (C.starProjection_isSymmetric).adjoint_eq

theorem projMat_mul_ortho {C C' : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod p))} (h : C ⟂ C') :
    projMat C * projMat C' = 0 := by
  apply Matrix.toEuclideanLin.injective
  rw [toE_mul, map_zero]; apply LinearMap.ext; intro x
  rw [LinearMap.comp_apply, toE_projMat, toE_projMat, LinearMap.zero_apply]
  have := congrArg (fun f => f x) h.starProjection_comp_starProjection
  simpa using this

theorem trace_projMat (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod p))) :
    (projMat C).trace = (Module.finrank ℂ C : ℂ) := by
  set b := (EuclideanSpace.basisFun (ι → ZMod p) ℂ).toBasis with hb
  have h1 : projMat C = LinearMap.toMatrix b b (C.starProjection : _ →ₗ[ℂ] _) := by
    unfold projMat
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_symm]
  rw [h1, ← LinearMap.trace_eq_matrix_trace]
  have hproj : LinearMap.IsProj C (C.starProjection : EuclideanSpace ℂ (ι → ZMod p) →ₗ[ℂ] _) :=
    ⟨fun x => C.starProjection_apply_mem x, fun x hx => Submodule.starProjection_eq_self_iff.mpr hx⟩
  exact hproj.trace

theorem sum_projMat {t : ℕ} (u : Fin t → QV p ι) (htop : ⨆ s, shiftedCode u s = ⊤) :
    ∑ s, projMat (shiftedCode u s) = 1 := by
  have hOF := shifted_orthogonalFamily u
  apply Matrix.toEuclideanLin.injective
  rw [map_sum, toE_one]
  apply LinearMap.ext; intro x
  rw [LinearMap.sum_apply, LinearMap.id_apply]
  simp_rw [toE_projMat]
  exact hOF.sum_projection_of_mem_iSup x (by rw [htop]; trivial)

/-- The syndrome map as a linear map. -/
def synLin {t : ℕ} (u : Fin t → QV p ι) : QV p ι →ₗ[ZMod p] (Fin t → ZMod p) :=
  LinearMap.pi fun j => (symp (p := p) (ι := ι)).flip (u j)

theorem synLin_apply {t : ℕ} (u : Fin t → QV p ι) (v : QV p ι) : synLin u v = syndrome u v := by
  ext j; simp [synLin, syndrome]

theorem symp_single1 (w : QV p ι) (i : ι) : symp (Pi.single i ((1 : ZMod p), (0 : ZMod p))) w = (w i).2 := by
  simp only [symp, LinearMap.mk₂_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [Pi.single_apply, hk]
  · simp

theorem symp_single2 (w : QV p ι) (i : ι) : symp (Pi.single i ((0 : ZMod p), (1 : ZMod p))) w = -(w i).1 := by
  simp only [symp, LinearMap.mk₂_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [Pi.single_apply, hk]
  · simp

theorem symp_nondeg (w : QV p ι) (h : ∀ v : QV p ι, symp v w = 0) : w = 0 := by
  funext i
  have h1 := h (Pi.single i (1, 0))
  have h2 := h (Pi.single i (0, 1))
  rw [symp_single1] at h1
  rw [symp_single2, neg_eq_zero] at h2
  exact Prod.ext h2 h1

theorem syndrome_surj {t : ℕ} (u : Fin t → QV p ι) (hu : LinearIndependent (ZMod p) u) :
    Function.Surjective (syndrome u) := by
  classical
  have hr : LinearMap.range (synLin u) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    apply hf0
    set a : Fin t → ZMod p := fun j => f (fun k => if j = k then 1 else 0) with ha
    have hfa : ∀ x, f x = ∑ j, x j * a j := by
      intro x; rw [LinearMap.pi_apply_eq_sum_univ f x]; simp [ha, smul_eq_mul]
    have hkill : ∀ v, symp v (∑ j, a j • u j) = 0 := by
      intro v
      have h0 : f (synLin u v) = 0 := hle (LinearMap.mem_range_self _ v)
      rw [hfa, synLin_apply] at h0
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
      rw [← h0]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [syndrome]; ring
    have h0 := symp_nondeg _ hkill
    have ha0 : ∀ j, a j = 0 := Fintype.linearIndependent_iff.mp hu a h0
    refine LinearMap.ext fun x => ?_
    rw [hfa]; simp [ha0]
  intro s
  have hs : s ∈ LinearMap.range (synLin u) := by rw [hr]; trivial
  obtain ⟨v, hv⟩ := LinearMap.mem_range.mp hs
  exact ⟨v, by rw [← synLin_apply]; exact hv⟩

theorem fiber_card {t : ℕ} (u : Fin t → QV p ι) (hu : LinearIndependent (ZMod p) u) (s : Fin t → ZMod p) :
    (Finset.univ.filter (fun v : QV p ι => syndrome u v = s)).card * p ^ t = p ^ (2 * Fintype.card ι) := by
  classical
  have hsurj := syndrome_surj u hu
  have heq : ∀ s', (Finset.univ.filter (fun v : QV p ι => syndrome u v = s')).card =
      (Finset.univ.filter (fun v : QV p ι => syndrome u v = s)).card := by
    intro s'
    obtain ⟨v0, hv0⟩ := hsurj (s' - s)
    apply Finset.card_bij (fun v _ => v - v0)
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [← synLin_apply, map_sub, synLin_apply, synLin_apply, hv, hv0]; abel
    · intro a _ b _ h; simpa using h
    · intro w hw
      refine ⟨w + v0, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [← synLin_apply, map_add, synLin_apply, synLin_apply, hw, hv0]; abel
  have hsum : ∑ s' : Fin t → ZMod p, (Finset.univ.filter (fun v : QV p ι => syndrome u v = s')).card =
      Fintype.card (QV p ι) := by
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise (fun v _ => Finset.mem_coe.mpr (Finset.mem_univ (syndrome u v)))).symm
  simp_rw [heq] at hsum
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fun, Fintype.card_prod, ZMod.card] at hsum
  rw [mul_comm, hsum, pow_mul, sq]

theorem finrank_shifted {t : ℕ} (u : Fin t → QV p ι) (hu : LinearIndependent (ZMod p) u)
    (hc : ∀ i j, pauliMat (u i) * pauliMat (u j) = pauliMat (u j) * pauliMat (u i)) (s : Fin t → ZMod p) :
    p ^ t * Module.finrank ℂ (shiftedCode u s) = p ^ Fintype.card ι := by
  have hall : ∀ s', Module.finrank ℂ (shiftedCode u s') = Module.finrank ℂ (shiftedCode u s) := by
    intro s'
    obtain ⟨v, hv⟩ := syndrome_surj u hu (s' - s)
    have := finrank_shift u s v
    rw [hv, add_sub_cancel] at this
    exact this
  have hsum := sum_projMat u (iSup_shifted_eq_top u hc)
  have htr := congrArg Matrix.trace hsum
  rw [Matrix.trace_sum, Matrix.trace_one] at htr
  simp_rw [trace_projMat, hall] at htr
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Fintype.card_fun, ZMod.card, nsmul_eq_mul] at htr
  exact_mod_cast htr

end Struct

end C312

namespace C312

variable {p : ℕ} [hp : Fact p.Prime]

section Decode
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `P(w)` acts on `C_0` as a unit scalar. -/
def ScalarOn {t : ℕ} (u : Fin t → QV p ι) (w : QV p ι) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ ψ ∈ shiftedCode u 0, Matrix.toEuclideanLin (pauliMat w) ψ = c • ψ

theorem scalarOn_zero {t : ℕ} (u : Fin t → QV p ι) : ScalarOn u 0 :=
  ⟨1, by simp, fun ψ _ => by rw [pauliMat_zero, toE_one, LinearMap.id_apply, one_smul]⟩

theorem scalarOn_add {t : ℕ} (u : Fin t → QV p ι) {x y : QV p ι} (hx : ScalarOn u x) (hy : ScalarOn u y) :
    ScalarOn u (x + y) := by
  obtain ⟨c1, hc1, h1⟩ := hx
  obtain ⟨c2, hc2, h2⟩ := hy
  refine ⟨(muN x y)⁻¹ * c1 * c2, ?_, fun ψ hψ => ?_⟩
  · rw [norm_mul, norm_mul, norm_inv, muN_norm, hc1, hc2]; simp
  · have hxy : pauliMat (x + y) = (muN x y)⁻¹ • (pauliMat x * pauliMat y) := by
      rw [pauliMat_mul, smul_smul, inv_mul_cancel₀ (muN_ne_zero x y), one_smul]
    rw [hxy, toE_smul, toE_mul, LinearMap.smul_apply, LinearMap.comp_apply, h2 ψ hψ, map_smul, h1 ψ hψ,
      smul_smul, smul_smul]
    congr 1; ring

theorem scalarOn_nsmul {t : ℕ} (u : Fin t → QV p ι) {x : QV p ι} (hx : ScalarOn u x) (k : ℕ) :
    ScalarOn u (k • x) := by
  induction k with
  | zero => rw [zero_nsmul]; exact scalarOn_zero u
  | succ k ih => rw [succ_nsmul]; exact scalarOn_add u ih hx

theorem scalarOn_span {t : ℕ} (u : Fin t → QV p ι) {w : QV p ι}
    (hw : w ∈ Submodule.span (ZMod p) (Set.range u)) : ScalarOn u w := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    refine ⟨1, by simp, fun ψ hψ => ?_⟩
    rw [mem_shifted] at hψ
    rw [hψ j, Pi.zero_apply, chi_zero, one_smul]
  | zero => exact scalarOn_zero u
  | add x y _ _ hx hy => exact scalarOn_add u hx hy
  | smul a x _ hx =>
    rw [← ZMod.natCast_zmod_val a, Nat.cast_smul_eq_nsmul]
    exact scalarOn_nsmul u hx a.val

theorem pauli_mul_proj0 {t : ℕ} (u : Fin t → QV p ι) {w : QV p ι} (hw : ScalarOn u w) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ pauliMat w * projMat (shiftedCode u 0) = c • projMat (shiftedCode u 0) := by
  obtain ⟨c, hc, h⟩ := hw
  refine ⟨c, hc, ?_⟩
  apply Matrix.toEuclideanLin.injective
  rw [toE_mul, toE_smul]
  apply LinearMap.ext; intro x
  rw [LinearMap.comp_apply, LinearMap.smul_apply, h _ (projMat_mem _ x)]

theorem proj_pauli_proj {t : ℕ} (u : Fin t → QV p ι) (e : QV p ι) :
    projMat (shiftedCode u (syndrome u e)) * pauliMat e * projMat (shiftedCode u 0) =
      pauliMat e * projMat (shiftedCode u 0) := by
  apply Matrix.toEuclideanLin.injective
  rw [toE_mul, toE_mul, toE_mul]
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply]
  apply projMat_fix
  have hmem : (Uv e) (Matrix.toEuclideanLin (projMat (shiftedCode u 0)) x) ∈
      (shiftedCode u 0).map ((Uv e).toLinearEquiv : EuclideanSpace ℂ (ι → ZMod p) →ₗ[ℂ] _) :=
    Submodule.mem_map_of_mem (projMat_mem _ x)
  rw [shifted_map, zero_add] at hmem
  exact hmem

theorem pauli_adj_mul (a w : QV p ι) :
    (pauliMat a)ᴴ * pauliMat (a + w) = (muN a w)⁻¹ • pauliMat w := by
  have h : pauliMat (a + w) = (muN a w)⁻¹ • (pauliMat a * pauliMat w) := by
    rw [pauliMat_mul, smul_smul, inv_mul_cancel₀ (muN_ne_zero a w), one_smul]
  rw [h, Matrix.mul_smul, ← Matrix.mul_assoc, pauliMat_unitary, Matrix.one_mul]

theorem symp_antisymm (x y : QV p ι) : symp x y = -symp y x := by
  simp only [symp, LinearMap.mk₂_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem mem_sympPerp_of_syndrome {t : ℕ} (u : Fin t → QV p ι) (x : QV p ι) (hx : syndrome u x = 0) :
    x ∈ sympPerp (Submodule.span (ZMod p) (Set.range u)) := by
  rw [sympPerp, Submodule.mem_orthogonalBilin_iff]
  intro y hy
  have hle : Submodule.span (ZMod p) (Set.range u) ≤ LinearMap.ker ((symp (p := p) (ι := ι)).flip x) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    show symp (u j) x = 0
    rw [symp_antisymm]
    have := congrFun hx j
    simp only [syndrome, Pi.zero_apply] at this
    rw [this, neg_zero]
  have := hle hy
  rw [LinearMap.mem_ker, LinearMap.flip_apply] at this
  exact this

/-- A chosen preimage of a syndrome. -/
noncomputable def eσ {t : ℕ} (u : Fin t → QV p ι) (σ : Fin t → ZMod p) : QV p ι :=
  if h : ∃ e, syndrome u e = σ then h.choose else 0

theorem syndrome_eσ {t : ℕ} (u : Fin t → QV p ι) (e : QV p ι) :
    syndrome u (eσ u (syndrome u e)) = syndrome u e := by
  have h : ∃ e', syndrome u e' = syndrome u e := ⟨e, rfl⟩
  unfold eσ
  rw [dif_pos h]
  exact h.choose_spec

noncomputable def Qsum {t : ℕ} (u : Fin t → QV p ι) : Matrix (ι → ZMod p) (ι → ZMod p) ℂ :=
  ∑ σ, projMat (shiftedCode u σ)

/-- The syndrome-decoding recovery: measure the syndrome `σ` and apply `P(D(e_σ))†`; the extra Kraus
operator `1 - Q` completes the family to a channel. -/
noncomputable def decKraus {t : ℕ} (u : Fin t → QV p ι) (D : QV p ι → QV p ι) :
    Option (Fin t → ZMod p) → Matrix (ι → ZMod p) (ι → ZMod p) ℂ :=
  fun o => o.elim (1 - Qsum u) (fun σ => (pauliMat (D (eσ u σ)))ᴴ * projMat (shiftedCode u σ))

theorem Qsum_conjTranspose {t : ℕ} (u : Fin t → QV p ι) : (Qsum u)ᴴ = Qsum u := by
  unfold Qsum; rw [Matrix.conjTranspose_sum]; simp_rw [projMat_conjTranspose]

theorem Qsum_mul_self {t : ℕ} (u : Fin t → QV p ι) : Qsum u * Qsum u = Qsum u := by
  unfold Qsum
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Finset.sum_eq_single σ]
  · exact projMat_mul_self _
  · intro σ' _ h; exact projMat_mul_ortho (shifted_ortho u (Ne.symm h))
  · simp

theorem decKraus_channel {t : ℕ} (u : Fin t → QV p ι) (D : QV p ι → QV p ι) : IsChannel (decKraus u D) := by
  unfold IsChannel
  rw [Fintype.sum_option]
  simp only [decKraus, Option.elim_none, Option.elim_some]
  have h1 : (1 - Qsum u)ᴴ * (1 - Qsum u) = 1 - Qsum u := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Qsum_conjTranspose]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Qsum_mul_self]
    abel
  have h2 : ∀ σ, ((pauliMat (D (eσ u σ)))ᴴ * projMat (shiftedCode u σ))ᴴ *
      ((pauliMat (D (eσ u σ)))ᴴ * projMat (shiftedCode u σ)) = projMat (shiftedCode u σ) := by
    intro σ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, projMat_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (pauliMat _), pauliMat_unitary', Matrix.one_mul, projMat_mul_self]
  rw [h1]
  simp_rw [h2]
  unfold Qsum
  abel

theorem trace_decode {t : ℕ} (u : Fin t → QV p ι) (A : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) (e : QV p ι) :
    (projMat (shiftedCode u 0) * (A * projMat (shiftedCode u (syndrome u e)) * pauliMat e)).trace =
      (A * pauliMat e * projMat (shiftedCode u 0)).trace := by
  rw [Matrix.trace_mul_comm]
  rw [show A * projMat (shiftedCode u (syndrome u e)) * pauliMat e * projMat (shiftedCode u 0) =
    A * (projMat (shiftedCode u (syndrome u e)) * pauliMat e * projMat (shiftedCode u 0)) by
      simp only [Matrix.mul_assoc]]
  rw [proj_pauli_proj, ← Matrix.mul_assoc]

theorem pauliMat_comm_of_iso {t : ℕ} (u : Fin t → QV p ι)
    (hiso : IsIsotropic (Submodule.span (ZMod p) (Set.range u))) (i j : Fin t) :
    pauliMat (u i) * pauliMat (u j) = pauliMat (u j) * pauliMat (u i) := by
  have hj : u j ∈ sympPerp (Submodule.span (ZMod p) (Set.range u)) :=
    hiso (Submodule.subset_span ⟨j, rfl⟩)
  rw [sympPerp, Submodule.mem_orthogonalBilin_iff] at hj
  have h0 : symp (u i) (u j) = 0 := hj (u i) (Submodule.subset_span ⟨i, rfl⟩)
  have := pauliMat_comm (u i) (u j)
  rw [h0, chi_zero, one_smul] at this
  exact this.symm

theorem decode_term_norm {t : ℕ} (u : Fin t → QV p ι) (hu : LinearIndependent (ZMod p) u)
    (hiso : IsIsotropic (Submodule.span (ZMod p) (Set.range u)))
    (D : QV p ι → QV p ι) (hD : IsSyndromeDecoder (Submodule.span (ZMod p) (Set.range u)) D)
    (e : QV p ι) (he : e - D e ∈ Submodule.span (ZMod p) (Set.range u)) :
    ‖(codeState (shiftedCode u 0) * ((pauliMat (D (eσ u (syndrome u e))))ᴴ *
        projMat (shiftedCode u (syndrome u e)) * pauliMat e)).trace‖ = 1 := by
  have hDe : D (eσ u (syndrome u e)) = D e := by
    refine (hD e _ (mem_sympPerp_of_syndrome u _ ?_)).symm
    rw [← synLin_apply, map_sub, synLin_apply, synLin_apply, syndrome_eσ, sub_self]
  rw [hDe, codeState_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_decode]
  obtain ⟨c, hc, hcP⟩ := pauli_mul_proj0 u (scalarOn_span u he)
  have hsplit : e = D e + (e - D e) := by abel
  have h1 : (pauliMat (D e))ᴴ * pauliMat e * projMat (shiftedCode u 0) =
      ((muN (D e) (e - D e))⁻¹ * c) • projMat (shiftedCode u 0) := by
    have hPe : pauliMat e = pauliMat (D e + (e - D e)) := by rw [← hsplit]
    rw [hPe, pauli_adj_mul, Matrix.smul_mul, hcP, smul_smul]
  rw [h1, Matrix.trace_smul, trace_projMat, smul_eq_mul]
  have hd : (Module.finrank ℂ (shiftedCode u 0) : ℂ) ≠ 0 := by
    have h := finrank_shifted u hu (pauliMat_comm_of_iso u hiso) 0
    have hpos : 0 < p ^ Fintype.card ι := pow_pos hp.out.pos _
    have : Module.finrank ℂ (shiftedCode u 0) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h; omega
    exact_mod_cast this
  rw [show ((Module.finrank ℂ (shiftedCode u 0) : ℂ))⁻¹ * (((muN (D e) (e - D e))⁻¹ * c) *
      (Module.finrank ℂ (shiftedCode u 0) : ℂ)) = (muN (D e) (e - D e))⁻¹ * c by field_simp]
  rw [norm_mul, norm_inv, muN_norm, hc]; norm_num

theorem tK_pauliPart {κ : Type} [Fintype κ] (K : κ → Matrix (ZMod p) (ZMod p) ℂ) (e : QV p ι) :
    tensorKraus (ι := ι) (pauliPartKraus K) e =
      (∏ j, ((Real.sqrt (pauliPart K (e j)) : ℝ) : ℂ)) • pauliMat e := by
  have : tensorKraus (ι := ι) (pauliPartKraus K) e =
      tprod (fun j => ((Real.sqrt (pauliPart K (e j)) : ℝ) : ℂ) • pauli1 (e j)) := rfl
  rw [this, tprod_smul]
  rfl

theorem norm_prod_sqrt_sq {κ : Type} [Fintype κ] (K : κ → Matrix (ZMod p) (ZMod p) ℂ) (e : QV p ι) :
    ‖(∏ j, ((Real.sqrt (pauliPart K (e j)) : ℝ) : ℂ))‖ ^ 2 = errProb (pauliPart K) e := by
  rw [norm_prod, ← Finset.prod_pow]
  unfold errProb
  refine Finset.prod_congr rfl (fun j _ => ?_)
  have h0 : 0 ≤ pauliPart K (e j) := Finset.sum_nonneg (fun _ _ => by positivity)
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h0]

open Classical in
theorem decode_fidelity {t : ℕ} {κ : Type} [Fintype κ] (u : Fin t → QV p ι)
    (hu : LinearIndependent (ZMod p) u)
    (hiso : IsIsotropic (Submodule.span (ZMod p) (Set.range u)))
    (D : QV p ι → QV p ι) (hD : IsSyndromeDecoder (Submodule.span (ZMod p) (Set.range u)) D)
    (K : κ → Matrix (ZMod p) (ZMod p) ℂ) :
    ∑ e : QV p ι, (if e - D e ∈ Submodule.span (ZMod p) (Set.range u) then errProb (pauliPart K) e else 0) ≤
      entFidelity (codeState (shiftedCode u 0))
        (composeKraus (decKraus u D) (tensorKraus (ι := ι) (pauliPartKraus K))) := by
  classical
  unfold entFidelity composeKraus
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e _
  have hterm : ‖(codeState (shiftedCode u 0) * (decKraus u D (some (syndrome u e)) *
      tensorKraus (ι := ι) (pauliPartKraus K) e)).trace‖ ^ 2 =
      errProb (pauliPart K) e * ‖(codeState (shiftedCode u 0) * ((pauliMat (D (eσ u (syndrome u e))))ᴴ *
        projMat (shiftedCode u (syndrome u e)) * pauliMat e)).trace‖ ^ 2 := by
    rw [tK_pauliPart, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul, mul_pow,
      norm_prod_sqrt_sq]
    rfl
  have hle : ‖(codeState (shiftedCode u 0) * (decKraus u D (some (syndrome u e)) *
      tensorKraus (ι := ι) (pauliPartKraus K) e)).trace‖ ^ 2 ≤
      ∑ o : Option (Fin t → ZMod p), ‖(codeState (shiftedCode u 0) * (decKraus u D o *
        tensorKraus (ι := ι) (pauliPartKraus K) e)).trace‖ ^ 2 :=
    Finset.single_le_sum (f := fun o => ‖(codeState (shiftedCode u 0) * (decKraus u D o *
        tensorKraus (ι := ι) (pauliPartKraus K) e)).trace‖ ^ 2) (fun o _ => by positivity)
      (Finset.mem_univ _)
  refine le_trans ?_ hle
  rw [hterm]
  by_cases he : e - D e ∈ Submodule.span (ZMod p) (Set.range u)
  · rw [if_pos he, decode_term_norm u hu hiso D hD e he]; simp
  · rw [if_neg he]
    have h0 : 0 ≤ errProb (pauliPart K) e := Finset.prod_nonneg (fun j _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    exact mul_nonneg h0 (sq_nonneg _)

/-- Trace form of the inner product of matrices viewed as vectors. -/
theorem trace_inner {n : Type} [Fintype n] (X Y : Matrix n n ℂ) :
    inner ℂ (WithLp.toLp 2 (fun ij : n × n => X ij.1 ij.2) : EuclideanSpace ℂ (n × n))
      (WithLp.toLp 2 (fun ij : n × n => Y ij.1 ij.2)) = (Xᴴ * Y).trace := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct,
    WithLp.ofLp_toLp, Pi.star_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
  ring

theorem trace_cs {n : Type} [Fintype n] (X Y : Matrix n n ℂ) :
    ‖(Xᴴ * Y).trace‖ ^ 2 ≤ (Xᴴ * X).trace.re * (Yᴴ * Y).trace.re := by
  have h1 := trace_inner X Y
  have h2 := trace_inner X X
  have h3 := trace_inner Y Y
  rw [inner_self_eq_norm_sq_to_K] at h2 h3
  rw [← h1, ← h2, ← h3]
  set vx : EuclideanSpace ℂ (n × n) := WithLp.toLp 2 (fun ij : n × n => X ij.1 ij.2)
  set vy : EuclideanSpace ℂ (n × n) := WithLp.toLp 2 (fun ij : n × n => Y ij.1 ij.2)
  have e1 : (((‖vx‖ : ℝ) : ℂ) ^ 2).re = ‖vx‖ ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have e2 : (((‖vy‖ : ℝ) : ℂ) ^ 2).re = ‖vy‖ ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) vx vy
  calc ‖inner ℂ vx vy‖ ^ 2 ≤ (‖vx‖ * ‖vy‖) ^ 2 := by gcongr
    _ = _ := by
      have : RCLike.ofReal ‖vx‖ = ((‖vx‖ : ℝ) : ℂ) := rfl
      have : RCLike.ofReal ‖vy‖ = ((‖vy‖ : ℝ) : ℂ) := rfl
      simp only [RCLike.ofReal] at *
      rw [mul_pow]
      congr 1
      · exact e1.symm
      · exact e2.symm

theorem entFidelity_le_one (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod p))) {κ : Type} [Fintype κ]
    (A : κ → Matrix (ι → ZMod p) (ι → ZMod p) ℂ) (hA : IsChannel A) :
    entFidelity (codeState C) A ≤ 1 := by
  unfold entFidelity
  rw [codeState_eq]
  set d := Module.finrank ℂ C with hd
  set P := projMat C with hP
  by_cases hd0 : d = 0
  · rw [hd0]; simp
  · have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
    have hPP : P * P = P := projMat_mul_self C
    have hPH : Pᴴ = P := projMat_conjTranspose C
    have htr : P.trace = (d : ℂ) := trace_projMat C
    have hterm : ∀ j, ‖((d : ℂ)⁻¹ • P * A j).trace‖ ^ 2 ≤ ((d : ℝ)⁻¹) ^ 2 * ((d : ℝ) * ((A j)ᴴ * A j * P).trace.re) := by
      intro j
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, norm_mul, mul_pow, norm_inv, Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hcs := trace_cs P (A j * P)
      have ea : (Pᴴ * (A j * P)).trace = (P * A j).trace := by
        rw [hPH, Matrix.trace_mul_comm, Matrix.mul_assoc, hPP, Matrix.trace_mul_comm]
      have eb : (Pᴴ * P).trace = (d : ℂ) := by rw [hPH, hPP, htr]
      have ec : ((A j * P)ᴴ * (A j * P)).trace = ((A j)ᴴ * A j * P).trace := by
        rw [Matrix.conjTranspose_mul, hPH]
        rw [show P * (A j)ᴴ * (A j * P) = P * ((A j)ᴴ * A j * P) by simp only [Matrix.mul_assoc]]
        rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hPP]
      rw [ea, eb, ec, Complex.natCast_re] at hcs
      exact hcs
    have hsum : ∑ j, ((A j)ᴴ * A j * P).trace.re = d := by
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul]
      unfold IsChannel at hA
      rw [hA, Matrix.one_mul, htr, Complex.natCast_re]
    calc ∑ j, ‖((d : ℂ)⁻¹ • P * A j).trace‖ ^ 2
        ≤ ∑ j, ((d : ℝ)⁻¹) ^ 2 * ((d : ℝ) * ((A j)ᴴ * A j * P).trace.re) := Finset.sum_le_sum (fun j _ => hterm j)
      _ = ((d : ℝ)⁻¹) ^ 2 * ((d : ℝ) * ∑ j, ((A j)ᴴ * A j * P).trace.re) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = 1 := by rw [hsum]; field_simp

end Decode

section Nu

theorem pauli_parseval (M : Matrix (ZMod p) (ZMod p) ℂ) :
    ((∑ a, ‖pauliCoeff M a‖ ^ 2 : ℝ) : ℂ) = (p : ℂ)⁻¹ * (Mᴴ * M).trace := by
  have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hMH : Mᴴ = ∑ a, star (pauliCoeff M a) • (pauli1 a)ᴴ := by
    conv_lhs => rw [pauli_expand M]
    rw [Matrix.conjTranspose_sum]
    simp_rw [Matrix.conjTranspose_smul]
  have htr : ∀ a, ((pauli1 a)ᴴ * M).trace = (p : ℂ) * pauliCoeff M a := by
    intro a; unfold pauliCoeff; field_simp
  rw [hMH, Finset.sum_mul, Matrix.trace_sum]
  simp_rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, htr]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have e1 : (p : ℂ)⁻¹ * (star (pauliCoeff M a) * ((p : ℂ) * pauliCoeff M a)) =
      star (pauliCoeff M a) * pauliCoeff M a := by field_simp
  rw [e1, Complex.star_def, Complex.conj_mul']

theorem pauliPart_isDist {κ : Type} [Fintype κ] (K : κ → Matrix (ZMod p) (ZMod p) ℂ) (hK : IsChannel K) :
    IsDist (pauliPart K) := by
  refine ⟨fun a => Finset.sum_nonneg (fun _ _ => by positivity), ?_⟩
  apply Complex.ofReal_injective
  unfold pauliPart
  rw [Finset.sum_comm, Complex.ofReal_sum]
  simp_rw [pauli_parseval]
  rw [← Finset.mul_sum, ← Matrix.trace_sum]
  unfold IsChannel at hK
  rw [hK, Matrix.trace_one, ZMod.card]
  have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [inv_mul_cancel₀ hpne, Complex.ofReal_one]

theorem entropyP_eq (ν : ZMod p × ZMod p → ℝ) : entropyP p ν = H2 ν / Real.logb 2 p := by
  unfold entropyP H2 Real.logb
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hlp : Real.log p ≠ 0 := (Real.log_pos hp1).ne'
  field_simp

end Nu

section Model1
variable {n m : ℕ}

theorem symp_prod (x y : QV p (Fin n × Fin m)) :
    symp x y = ∑ i, symp (fun ℓ => x (i, ℓ)) (fun ℓ => y (i, ℓ)) := by
  simp only [symp, LinearMap.mk₂_apply]
  rw [Fintype.sum_prod_type]

theorem PhiMap_apply (Φ : Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m))) (x : QV p (Fin n × Fin m))
    (i : Fin n) (ℓ : Fin m) : PhiMap Φ x (i, ℓ) = Φ i (fun ℓ' => x (i, ℓ')) ℓ := rfl

theorem PhiMap_symp (Φ : Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m)))
    (hΦ : Φ ∈ model1Space p (Fin n) (Fin m)) (x y : QV p (Fin n × Fin m)) :
    symp (PhiMap Φ x) (PhiMap Φ y) = symp x y := by
  rw [symp_prod, symp_prod x y]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  show symp (Φ i (fun ℓ => x (i, ℓ))) (Φ i (fun ℓ => y (i, ℓ))) = symp (fun ℓ => x (i, ℓ)) (fun ℓ => y (i, ℓ))
  exact hΦ i _ _

theorem model1Code_iso (Lout : Submodule (ZMod p) (QV p (Fin n × Fin m))) (hL : IsIsotropic Lout)
    (Φ : Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m))) (hΦ : Φ ∈ model1Space p (Fin n) (Fin m)) :
    IsIsotropic (model1Code Lout Φ) := by
  intro a ha
  rw [sympPerp, Submodule.mem_orthogonalBilin_iff]
  intro b hb
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hb
  rw [PhiMap_symp Φ hΦ]
  have := hL hx
  rw [sympPerp, Submodule.mem_orthogonalBilin_iff] at this
  exact this y hy

theorem symplectic_injective (φ : QV p (Fin m) →ₗ[ZMod p] QV p (Fin m)) (hφ : IsSymplectic φ) :
    Function.Injective φ := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  apply symp_nondeg
  intro v
  rw [← hφ v y, hy, map_zero]

theorem PhiMap_injective (Φ : Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m)))
    (hΦ : Φ ∈ model1Space p (Fin n) (Fin m)) : Function.Injective (PhiMap Φ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  funext ⟨i, ℓ⟩
  have h1 : Φ i (fun ℓ' => x (i, ℓ')) = 0 := by
    funext ℓ'
    exact congrFun hx (i, ℓ')
  have h2 := symplectic_injective (Φ i) (hΦ i) (h1.trans (map_zero _).symm)
  exact congrFun h2 ℓ

theorem finrank_model1Code (Lout : Submodule (ZMod p) (QV p (Fin n × Fin m)))
    (Φ : Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m))) (hΦ : Φ ∈ model1Space p (Fin n) (Fin m)) :
    Module.finrank (ZMod p) (model1Code Lout Φ) = Module.finrank (ZMod p) Lout :=
  (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (PhiMap Φ) (PhiMap_injective Φ hΦ) Lout)).symm

end Model1

end C312

namespace C312

variable {p : ℕ} [hp : Fact p.Prime]

section Final
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem tprod_sum_fun {κ : Type} [Fintype κ] (M : κ → Matrix (ZMod p) (ZMod p) ℂ) :
    tprod (ι := ι) (fun _ => ∑ j, M j) = ∑ f : ι → κ, tprod (fun i => M (f i)) := by
  ext y x
  simp only [tprod, Matrix.sum_apply]
  rw [Fintype.prod_sum (fun i j => M j (y i) (x i))]

theorem tensorKraus_channel {κ : Type} [Fintype κ] (K : κ → Matrix (ZMod p) (ZMod p) ℂ) (hK : IsChannel K) :
    IsChannel (tensorKraus (ι := ι) K) := by
  unfold IsChannel
  have h1 : ∀ f : ι → κ, (tensorKraus (ι := ι) K f)ᴴ * tensorKraus (ι := ι) K f =
      tprod (fun i => (K (f i))ᴴ * K (f i)) := by
    intro f
    have : tensorKraus (ι := ι) K f = tprod (fun i => K (f i)) := rfl
    rw [this, tprod_conjTranspose, tprod_mul]
  simp_rw [h1]
  rw [← tprod_sum_fun (fun j => (K j)ᴴ * K j)]
  unfold IsChannel at hK
  rw [hK]; exact tprod_one

theorem composeKraus_channel {β κ : Type} [Fintype β] [Fintype κ]
    (B : β → Matrix (ι → ZMod p) (ι → ZMod p) ℂ) (T : κ → Matrix (ι → ZMod p) (ι → ZMod p) ℂ)
    (hB : IsChannel B) (hT : IsChannel T) : IsChannel (composeKraus B T) := by
  unfold IsChannel composeKraus at *
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have e : ∀ i j, (B i * T j)ᴴ * (B i * T j) = (T j)ᴴ * ((B i)ᴴ * B i) * T j := by
    intro i j; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  simp_rw [e]
  have e2 : ∀ j, ∑ i, (T j)ᴴ * ((B i)ᴴ * B i) * T j = (T j)ᴴ * T j := by
    intro j
    rw [← Finset.sum_mul, ← Finset.mul_sum, hB, Matrix.mul_one]
  simp_rw [e2]
  exact hT

theorem conj_channel {β : Type} [Fintype β] (B : β → Matrix (ι → ZMod p) (ι → ZMod p) ℂ) (hB : IsChannel B)
    (v : QV p ι) : IsChannel (fun i => pauliMat v * B i * (pauliMat v)ᴴ) := by
  unfold IsChannel at *
  have e : ∀ i, (pauliMat v * B i * (pauliMat v)ᴴ)ᴴ * (pauliMat v * B i * (pauliMat v)ᴴ) =
      pauliMat v * ((B i)ᴴ * B i) * (pauliMat v)ᴴ := by
    intro i
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (pauliMat v)ᴴ (pauliMat v), pauliMat_unitary, Matrix.one_mul]
  simp_rw [e]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hB, Matrix.mul_one, pauliMat_unitary']

theorem isChannel_reindex {β γ : Type} [Fintype β] [Fintype γ]
    (B : β → Matrix (ι → ZMod p) (ι → ZMod p) ℂ) (e : γ ≃ β) (hB : IsChannel B) :
    IsChannel (fun i => B (e i)) := by
  unfold IsChannel at *
  rw [← hB]
  exact Fintype.sum_equiv e _ _ (fun i => rfl)

theorem entFidelity_reindex {β γ κ : Type} [Fintype β] [Fintype γ] [Fintype κ]
    (σ : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) (B : β → Matrix (ι → ZMod p) (ι → ZMod p) ℂ) (e : γ ≃ β)
    (T : κ → Matrix (ι → ZMod p) (ι → ZMod p) ℂ) :
    entFidelity σ (composeKraus (fun i => B (e i)) T) = entFidelity σ (composeKraus B T) := by
  unfold entFidelity composeKraus
  exact Fintype.sum_equiv (e.prodCongr (Equiv.refl κ)) _ _ (fun x => rfl)

/-- The recovery `R_v` with Kraus operators `P(v) B_i P(v)†`. -/
noncomputable def recV {t : ℕ} (u : Fin t → QV p ι) (D : QV p ι → QV p ι) (v : QV p ι) :
    Option (Fin t → ZMod p) → Matrix (ι → ZMod p) (ι → ZMod p) ℂ :=
  fun o => pauliMat v * decKraus u D o * (pauliMat v)ᴴ

/-- `F_e(C_{syn(v)}, R_v ∘ N^{⊗N})`. -/
noncomputable def FvF {t : ℕ} {κ : Type} [Fintype κ] (u : Fin t → QV p ι) (D : QV p ι → QV p ι)
    (K : κ → Matrix (ZMod p) (ZMod p) ℂ) (v : QV p ι) : ℝ :=
  entFidelity (codeState (shiftedCode u (syndrome u v))) (composeKraus (recV u D v) (tensorKraus (ι := ι) K))

/-- A shift of syndrome `s` maximizing the fidelity. -/
noncomputable def vbest {t : ℕ} {κ : Type} [Fintype κ] (u : Fin t → QV p ι) (D : QV p ι → QV p ι)
    (K : κ → Matrix (ZMod p) (ZMod p) ℂ) (s : Fin t → ZMod p) : QV p ι := by
  classical
  exact if h : ∃ v, syndrome u v = s ∧ ∀ v', syndrome u v' = s → FvF u D K v' ≤ FvF u D K v then
    h.choose else 0

theorem vbest_spec {t : ℕ} {κ : Type} [Fintype κ] (u : Fin t → QV p ι) (D : QV p ι → QV p ι)
    (K : κ → Matrix (ZMod p) (ZMod p) ℂ) (s : Fin t → ZMod p) (hs : ∃ v, syndrome u v = s) :
    syndrome u (vbest u D K s) = s ∧ ∀ v, syndrome u v = s → FvF u D K v ≤ FvF u D K (vbest u D K s) := by
  have hne : (Finset.univ.filter fun v : QV p ι => syndrome u v = s).Nonempty := by
    obtain ⟨v, hv⟩ := hs; exact ⟨v, by simp [hv]⟩
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image _ (FvF u D K) hne
  have hex : ∃ v, syndrome u v = s ∧ ∀ v', syndrome u v' = s → FvF u D K v' ≤ FvF u D K v := by
    refine ⟨x, ?_, fun v' hv' => hmax v' (by simp [hv'])⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact hx
  unfold vbest
  rw [dif_pos hex]
  exact hex.choose_spec

theorem FvF_le_one {t : ℕ} {κ : Type} [Fintype κ] (u : Fin t → QV p ι) (D : QV p ι → QV p ι)
    (K : κ → Matrix (ZMod p) (ZMod p) ℂ) (hK : IsChannel K) (v : QV p ι) : FvF u D K v ≤ 1 :=
  entFidelity_le_one _ _ (composeKraus_channel _ _ (conj_channel _ (decKraus_channel u D) v)
    (tensorKraus_channel K hK))

theorem sum_errProb' {κ : Type} [Fintype κ] (K : κ → Matrix (ZMod p) (ZMod p) ℂ) (hK : IsChannel K) :
    ∑ e : QV p ι, errProb (pauliPart K) e = 1 := by
  unfold errProb
  rw [← Fintype.prod_sum (fun _ a => pauliPart K a), (pauliPart_isDist K hK).2]
  simp

open Classical in
theorem avg_bound {t : ℕ} {κ : Type} [Fintype κ] (u : Fin t → QV p ι)
    (hu : LinearIndependent (ZMod p) u)
    (hiso : IsIsotropic (Submodule.span (ZMod p) (Set.range u)))
    (D : QV p ι → QV p ι) (hD : IsSyndromeDecoder (Submodule.span (ZMod p) (Set.range u)) D)
    (K : κ → Matrix (ZMod p) (ZMod p) ℂ) (hK : IsChannel K) :
    (p : ℝ) ^ t * (1 - decoderFailProb (Submodule.span (ZMod p) (Set.range u)) (pauliPart K) D) ≤
      ∑ s, FvF u D K (vbest u D K s) := by
  set L := Submodule.span (ZMod p) (Set.range u) with hL
  have h311 : (∑ v : QV p ι, FvF u D K v) / (p : ℝ) ^ (2 * Fintype.card ι) =
      entFidelity (codeState (shiftedCode u 0))
        (composeKraus (decKraus u D) (tensorKraus (ι := ι) (pauliPartKraus K))) :=
    lemma311 u K (decKraus u D)
  have hdec := decode_fidelity u hu hiso D hD K
  have hfail : ∑ e : QV p ι, (if e - D e ∈ L then errProb (pauliPart K) e else 0) =
      1 - decoderFailProb L (pauliPart K) D := by
    unfold decoderFailProb
    rw [← sum_errProb' (ι := ι) K hK, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases h : e - D e ∈ L
    · rw [if_pos h, if_pos h, add_zero]
    · rw [if_neg h, if_neg h, zero_add]
  have hsurj := syndrome_surj u hu
  set c0 := (Finset.univ.filter (fun v : QV p ι => syndrome u v = 0)).card with hc0
  have hfib0 : (c0 : ℝ) * (p : ℝ) ^ t = (p : ℝ) ^ (2 * Fintype.card ι) := by
    exact_mod_cast fiber_card u hu 0
  have hc0pos : (0 : ℝ) < c0 := by
    have : 0 < c0 := Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← synLin_apply, map_zero]⟩⟩
    exact_mod_cast this
  have hsumv : ∑ v : QV p ι, FvF u D K v ≤ (c0 : ℝ) * ∑ s, FvF u D K (vbest u D K s) := by
    rw [← Finset.sum_fiberwise Finset.univ (syndrome u) (FvF u D K), Finset.mul_sum]
    apply Finset.sum_le_sum; intro s _
    have hcard : (Finset.univ.filter (fun v : QV p ι => syndrome u v = s)).card = c0 := by
      have h1 := fiber_card u hu s; have h2 := fiber_card u hu 0
      have hpt : 0 < p ^ t := pow_pos hp.out.pos t
      exact Nat.eq_of_mul_eq_mul_right hpt (h1.trans h2.symm)
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum; intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact (vbest_spec u D K s (hsurj s)).2 v hv
  have hpt : (0 : ℝ) < (p : ℝ) ^ t := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    positivity
  calc (p : ℝ) ^ t * (1 - decoderFailProb L (pauliPart K) D)
      = (p : ℝ) ^ t * ∑ e : QV p ι, (if e - D e ∈ L then errProb (pauliPart K) e else 0) := by rw [hfail]
    _ ≤ (p : ℝ) ^ t * entFidelity (codeState (shiftedCode u 0))
        (composeKraus (decKraus u D) (tensorKraus (ι := ι) (pauliPartKraus K))) :=
        mul_le_mul_of_nonneg_left hdec hpt.le
    _ = (p : ℝ) ^ t * ((∑ v : QV p ι, FvF u D K v) / (p : ℝ) ^ (2 * Fintype.card ι)) := by rw [h311]
    _ ≤ (p : ℝ) ^ t * (((c0 : ℝ) * ∑ s, FvF u D K (vbest u D K s)) / (p : ℝ) ^ (2 * Fintype.card ι)) := by
        apply mul_le_mul_of_nonneg_left _ hpt.le
        apply div_le_div_of_nonneg_right hsumv (by positivity)
    _ = ∑ s, FvF u D K (vbest u D K s) := by
        rw [← hfib0]
        field_simp

theorem markov_count {B : Type} (T : Finset B) (F : B → ℝ) (hF : ∀ s ∈ T, F s ≤ 1) (δ b : ℝ) (hb : 0 < b)
    (hsum : (T.card : ℝ) * (1 - δ) ≤ ∑ s ∈ T, F s) [DecidablePred (fun s => 1 - b ≤ F s)] :
    (T.card : ℝ) * (1 - δ / b) ≤ ((T.filter (fun s => 1 - b ≤ F s)).card : ℝ) := by
  set bad := T.filter (fun s => ¬ (1 - b ≤ F s)) with hbad_def
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun s => 1 - b ≤ F s)
  have hbad : (bad.card : ℝ) * b ≤ (T.card : ℝ) * δ := by
    calc (bad.card : ℝ) * b = ∑ _s ∈ bad, b := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ bad, (1 - F s) := by
          apply Finset.sum_le_sum; intro s hs
          simp only [hbad_def, Finset.mem_filter] at hs
          have := not_le.mp hs.2
          linarith
      _ ≤ ∑ s ∈ T, (1 - F s) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro s hs _; linarith [hF s hs]
      _ = (T.card : ℝ) - ∑ s ∈ T, F s := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (T.card : ℝ) * δ := by linarith
  have h1 : ((T.filter (fun s => 1 - b ≤ F s)).card : ℝ) + bad.card = T.card := by exact_mod_cast hsplit
  have h2 : (bad.card : ℝ) ≤ (T.card : ℝ) * δ / b := by rw [le_div_iff₀ hb]; exact hbad
  have : (T.card : ℝ) * (1 - δ / b) = T.card - (T.card : ℝ) * δ / b := by ring
  linarith

end Final

end C312

open C312 in
theorem solution {p : ℕ} [Fact p.Prime] {r : ℕ} (K : Fin r → Matrix (ZMod p) (ZMod p) ℂ)
    (hK : IsChannel K) (R : ℝ) (hR0 : 0 < R) (hR : R < 1 - entropyP p (pauliPart K)) :
    ∃ γ > 0, ∃ c > 0, ∃ N₀ : ℕ, ∀ n m : ℕ, N₀ ≤ m * n → ∀ k : ℕ, (k : ℝ) = R * n →
      ∀ Lout : Submodule (ZMod p) (QV p (Fin n × Fin m)), IsStabCode Lout k →
      (∀ z : QV p (Fin n × Fin m),
        unifProb (model1Space p (Fin n) (Fin m)) (fun Φ => z ∈ logicals (model1Code Lout Φ)) ≤
          (p : ℝ) ^ (-((m * n : ℕ) : ℝ) * (1 - R - γ))) →
      ∀ (t : ℕ) (u : (Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m))) → Fin t → QV p (Fin n × Fin m)),
      (∀ Φ ∈ model1Space p (Fin n) (Fin m), LinearIndependent (ZMod p) (u Φ) ∧
        Submodule.span (ZMod p) (Set.range (u Φ)) = model1Code Lout Φ) →
      (∀ Φ ∈ model1Space p (Fin n) (Fin m), ∀ s : Fin t → ZMod p,
        Module.finrank ℂ (shiftedCode (u Φ) s) = p ^ (m * k)) ∧
      ∃ (r₀ : ℕ) (Rec : (Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m))) → (Fin t → ZMod p) →
          Fin r₀ → Matrix (Fin n × Fin m → ZMod p) (Fin n × Fin m → ZMod p) ℂ),
        (∀ Φ s, IsChannel (Rec Φ s)) ∧
        1 - Real.exp (-c * n) ≤ unifProb (model1Space p (Fin n) (Fin m) ×ˢ Set.univ)
          (fun x => 1 - Real.exp (-c * n) ≤ entFidelity (codeState (shiftedCode (u x.1) x.2))
            (composeKraus (Rec x.1 x.2) (tensorKraus (ι := Fin n × Fin m) K))) := by
  classical
  have hpP : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpP.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hνD : IsDist (pauliPart K) := pauliPart_isDist K hK
  set ε₀ := 1 - entropyP p (pauliPart K) - R with hε₀
  have hε₀pos : 0 < ε₀ := by rw [hε₀]; linarith
  have hRle : R ≤ 1 - H2 (pauliPart K) / Real.logb 2 p - ε₀ := by
    rw [← entropyP_eq, hε₀]; linarith
  obtain ⟨γ, hγ, c', hc', N₀, hmain⟩ := RandQLDPCGV.corollary_3_9 (pauliPart K) hνD ε₀ hε₀pos
  refine ⟨γ, hγ, c' / 4, by positivity, max N₀ (⌈2 * Real.log 2 / c'⌉₊ + 1), ?_⟩
  intro n m hN k hk Lout hL hpt t u hbasis
  have hN0 : N₀ ≤ m * n := le_trans (le_max_left _ _) hN
  have hN1 : ⌈2 * Real.log 2 / c'⌉₊ + 1 ≤ m * n := le_trans (le_max_right _ _) hN
  have hcor := hmain n m hN0 R hR0 hRle k hk Lout hL hpt
  have hiso : ∀ Φ ∈ model1Space p (Fin n) (Fin m),
      IsIsotropic (Submodule.span (ZMod p) (Set.range (u Φ))) := by
    intro Φ hΦ; rw [(hbasis Φ hΦ).2]; exact model1Code_iso Lout hL.1 Φ hΦ
  have ht : ∀ Φ ∈ model1Space p (Fin n) (Fin m), t + m * k = m * n := by
    intro Φ hΦ
    have h1 := finrank_span_eq_card (hbasis Φ hΦ).1
    rw [(hbasis Φ hΦ).2, finrank_model1Code Lout Φ hΦ, Fintype.card_fin] at h1
    have h2 := hL.2
    simp only [Fintype.card_fin] at h2
    omega
  refine ⟨?_, ?_⟩
  · intro Φ hΦ s
    have hfin := finrank_shifted (u Φ) (hbasis Φ hΦ).1 (pauliMat_comm_of_iso (u Φ) (hiso Φ hΦ)) s
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hfin
    have : n * m = t + m * k := by rw [ht Φ hΦ]; ring
    rw [this, pow_add] at hfin
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hpP.pos t) hfin
  · have hex : ∀ Φ : Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m)),
        ∃ D : {D : QV p (Fin n × Fin m) → QV p (Fin n × Fin m) // IsSyndromeDecoder (model1Code Lout Φ) D},
          decoderFailProb (model1Code Lout Φ) (pauliPart K) D.1 =
            pauliFailProb (model1Code Lout Φ) (pauliPart K) := by
      intro Φ
      haveI : Nonempty {D : QV p (Fin n × Fin m) → QV p (Fin n × Fin m) //
          IsSyndromeDecoder (model1Code Lout Φ) D} := ⟨⟨fun _ => 0, fun _ _ _ => rfl⟩⟩
      exact exists_eq_ciInf_of_finite
    choose Dopt hDopt using hex
    let eqv : Fin (Fintype.card (Option (Fin t → ZMod p))) ≃ Option (Fin t → ZMod p) :=
      (Fintype.equivFin _).symm
    refine ⟨Fintype.card (Option (Fin t → ZMod p)),
      fun Φ s i => recV (u Φ) (Dopt Φ).1 (vbest (u Φ) (Dopt Φ).1 K s) (eqv i), ?_, ?_⟩
    · intro Φ s
      exact isChannel_reindex _ eqv (conj_channel _ (decKraus_channel (u Φ) (Dopt Φ).1) _)
    · -- constants
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · rw [h, zero_mul] at hN1; omega
        · exact h
      have hn1 : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · rw [h, mul_zero] at hN1; omega
        · exact h
      set Nr : ℝ := (m : ℝ) * n with hNr
      have hnN : (n : ℝ) ≤ Nr := by
        rw [hNr]
        have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        nlinarith
      have hNbig : 2 * Real.log 2 / c' < Nr := by
        have h1 := Nat.le_ceil (2 * Real.log 2 / c')
        have h2 : ((⌈2 * Real.log 2 / c'⌉₊ + 1 : ℕ) : ℝ) ≤ ((m * n : ℕ) : ℝ) := by exact_mod_cast hN1
        push_cast at h2
        rw [hNr]; linarith
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      set b := Real.exp (-(c' / 4) * n) with hb
      set a := Real.exp (-c' * Nr) with ha
      have hapos : 0 < a := Real.exp_pos _
      have hbpos : 0 < b := Real.exp_pos _
      have hb1 : b ≤ 1 := by
        rw [hb]; apply Real.exp_le_one_iff.mpr
        have : 0 ≤ c' / 4 * n := by positivity
        linarith
      have hab : a + a / b ≤ b := by
        have e1 : a / b = Real.exp (-c' * Nr + (c' / 4) * n) := by
          rw [ha, hb, ← Real.exp_sub]; congr 1; ring
        have e2 : a / b ≤ Real.exp (-(3 / 4) * c' * Nr) := by
          rw [e1]; apply Real.exp_le_exp.mpr; nlinarith
        have e3 : a ≤ a / b := le_div_self hapos.le hbpos hb1
        have e4 : Real.exp (-(1 / 4) * c' * Nr) ≤ b := by
          rw [hb]; apply Real.exp_le_exp.mpr; nlinarith
        have e5 : 2 * Real.exp (-(3 / 4) * c' * Nr) ≤ Real.exp (-(1 / 4) * c' * Nr) := by
          have h2 : (2 : ℝ) ≤ Real.exp ((1 / 2) * c' * Nr) := by
            have : Real.log 2 ≤ (1 / 2) * c' * Nr := by
              have := (div_lt_iff₀ hc').mp hNbig
              linarith
            calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
              _ ≤ _ := Real.exp_le_exp.mpr this
          have h3 : Real.exp (-(1 / 4) * c' * Nr) =
              Real.exp (-(3 / 4) * c' * Nr) * Real.exp ((1 / 2) * c' * Nr) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [h3]
          have h4 := Real.exp_pos (-(3 / 4) * c' * Nr)
          nlinarith
        linarith
      -- finite sample spaces
      haveI hfinL : Finite (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m)) := Module.finite_of_finite (ZMod p)
      letI : Fintype (Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m))) := Fintype.ofFinite _
      set SPF : Finset (Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m))) :=
        Finset.univ.filter fun Φ => Φ ∈ model1Space p (Fin n) (Fin m) with hSPF
      have hspace : model1Space p (Fin n) (Fin m) = ↑SPF := by
        ext Φ
        simp [hSPF]
      have hmemS : ∀ Φ ∈ SPF, Φ ∈ model1Space p (Fin n) (Fin m) := fun Φ h => by
        simpa [hSPF] using h
      have hid : (fun _ => LinearMap.id) ∈ SPF := by
        simp only [hSPF, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i u v
        rfl
      have hSPpos : (0 : ℝ) < SPF.card := by exact_mod_cast Finset.card_pos.mpr ⟨_, hid⟩
      have hunif : ∀ (E : (Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m))) → Prop) [DecidablePred E],
          unifProb (model1Space p (Fin n) (Fin m)) E = ((SPF.filter E).card : ℝ) / SPF.card := by
        intro E _
        unfold unifProb
        rw [hspace, Set.ncard_coe_finset]
        congr 2
        rw [← Set.ncard_coe_finset]
        congr 1
        ext Ψ
        simp
      set T : Finset (Fin t → ZMod p) := Finset.univ with hT
      have hTcard : (T.card : ℝ) = (p : ℝ) ^ t := by
        rw [hT, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; ring
      have hunif2 : ∀ (E : (Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m))) × (Fin t → ZMod p) → Prop)
          [DecidablePred E], unifProb (model1Space p (Fin n) (Fin m) ×ˢ Set.univ) E =
            (((SPF ×ˢ T).filter E).card : ℝ) / ((SPF ×ˢ T).card : ℝ) := by
        intro E _
        unfold unifProb
        have h1 : model1Space p (Fin n) (Fin m) ×ˢ (Set.univ : Set (Fin t → ZMod p)) = ↑(SPF ×ˢ T) := by
          rw [hspace, Finset.coe_product, hT, Finset.coe_univ]
        rw [h1, Set.ncard_coe_finset]
        congr 2
        rw [← Set.ncard_coe_finset]
        congr 1
        ext x
        simp
      -- the fidelity of the recovery is `FvF` at the best shift
      have hFeq : ∀ Φ ∈ model1Space p (Fin n) (Fin m), ∀ s,
          entFidelity (codeState (shiftedCode (u Φ) s))
            (composeKraus (fun i => recV (u Φ) (Dopt Φ).1 (vbest (u Φ) (Dopt Φ).1 K s) (eqv i))
              (tensorKraus (ι := Fin n × Fin m) K)) =
            FvF (u Φ) (Dopt Φ).1 K (vbest (u Φ) (Dopt Φ).1 K s) := by
        intro Φ hΦ s
        rw [entFidelity_reindex]
        have hs := (vbest_spec (u Φ) (Dopt Φ).1 K s (syndrome_surj (u Φ) (hbasis Φ hΦ).1 s)).1
        unfold FvF
        rw [hs]
      -- the average bound
      have hAvg : ∀ Φ ∈ model1Space p (Fin n) (Fin m),
          (T.card : ℝ) * (1 - pauliFailProb (model1Code Lout Φ) (pauliPart K)) ≤
            ∑ s ∈ T, FvF (u Φ) (Dopt Φ).1 K (vbest (u Φ) (Dopt Φ).1 K s) := by
        intro Φ hΦ
        have hD : IsSyndromeDecoder (Submodule.span (ZMod p) (Set.range (u Φ))) (Dopt Φ).1 := by
          rw [(hbasis Φ hΦ).2]; exact (Dopt Φ).2
        have h := avg_bound (u Φ) (hbasis Φ hΦ).1 (hiso Φ hΦ) (Dopt Φ).1 hD K hK
        rw [(hbasis Φ hΦ).2, hDopt Φ] at h
        rw [hTcard]
        exact h
      -- good `Φ`
      set Good := SPF.filter (fun Φ => pauliFailProb (model1Code Lout Φ) (pauliPart K) ≤ a) with hGood
      have hGoodcard : (1 - a) * SPF.card ≤ Good.card := by
        have h := hcor
        rw [hunif, le_div_iff₀ hSPpos] at h
        exact h
      have hgoodcount : ∀ Φ ∈ Good, (T.card : ℝ) * (1 - a / b) ≤
          ((T.filter (fun s => 1 - b ≤ FvF (u Φ) (Dopt Φ).1 K (vbest (u Φ) (Dopt Φ).1 K s))).card : ℝ) := by
        intro Φ hΦG
        have hΦ : Φ ∈ model1Space p (Fin n) (Fin m) := hmemS Φ (Finset.mem_filter.mp hΦG).1
        have hδ : pauliFailProb (model1Code Lout Φ) (pauliPart K) ≤ a := (Finset.mem_filter.mp hΦG).2
        have hmk := markov_count T (fun s => FvF (u Φ) (Dopt Φ).1 K (vbest (u Φ) (Dopt Φ).1 K s))
          (fun s _ => FvF_le_one _ _ K hK _) _ b hbpos (hAvg Φ hΦ)
        refine le_trans ?_ hmk
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have : pauliFailProb (model1Code Lout Φ) (pauliPart K) / b ≤ a / b :=
          div_le_div_of_nonneg_right hδ hbpos.le
        linarith
      -- the event
      set E : (Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m))) × (Fin t → ZMod p) → Prop := fun x =>
        1 - b ≤ entFidelity (codeState (shiftedCode (u x.1) x.2))
          (composeKraus (fun i => recV (u x.1) (Dopt x.1).1 (vbest (u x.1) (Dopt x.1).1 K x.2) (eqv i))
            (tensorKraus (ι := Fin n × Fin m) K)) with hE
      change 1 - b ≤ unifProb (model1Space p (Fin n) (Fin m) ×ˢ Set.univ) E
      rw [hunif2, Finset.card_product]
      have hprod : ((SPF ×ˢ T).filter E).card = ∑ Φ ∈ SPF, (T.filter (fun s => E (Φ, s))).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl (fun Φ _ => ?_)
        rw [Finset.card_filter]
      have hfilt : ∀ Φ ∈ Good, T.filter (fun s => E (Φ, s)) =
          T.filter (fun s => 1 - b ≤ FvF (u Φ) (Dopt Φ).1 K (vbest (u Φ) (Dopt Φ).1 K s)) := by
        intro Φ hΦG
        have hΦ := hmemS Φ (Finset.mem_filter.mp hΦG).1
        apply Finset.filter_congr
        intro s _
        simp only [hE]
        rw [hFeq Φ hΦ s]
      have hcount : (Good.card : ℝ) * ((T.card : ℝ) * (1 - a / b)) ≤ (((SPF ×ˢ T).filter E).card : ℝ) := by
        rw [hprod, Nat.cast_sum]
        calc (Good.card : ℝ) * ((T.card : ℝ) * (1 - a / b))
            = ∑ _Φ ∈ Good, ((T.card : ℝ) * (1 - a / b)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ Φ ∈ Good, ((T.filter (fun s => E (Φ, s))).card : ℝ) := by
              apply Finset.sum_le_sum; intro Φ hΦG
              rw [hfilt Φ hΦG]
              exact hgoodcount Φ hΦG
          _ ≤ ∑ Φ ∈ SPF, ((T.filter (fun s => E (Φ, s))).card : ℝ) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              intro _ _ _; exact Nat.cast_nonneg _
      have hTpos : (0 : ℝ) < T.card := by rw [hTcard]; positivity
      have hab1 : 0 ≤ 1 - a / b := by
        have : a / b ≤ b := by linarith
        linarith
      rw [Nat.cast_mul, le_div_iff₀ (mul_pos hSPpos hTpos)]
      have hfinal : (1 - b) ≤ (1 - a) * (1 - a / b) := by
        have : 0 ≤ a * (a / b) := by positivity
        nlinarith
      calc (1 - b) * ((SPF.card : ℝ) * T.card)
          ≤ (1 - a) * (1 - a / b) * ((SPF.card : ℝ) * T.card) :=
            mul_le_mul_of_nonneg_right hfinal (mul_pos hSPpos hTpos).le
        _ = ((1 - a) * SPF.card) * ((T.card : ℝ) * (1 - a / b)) := by ring
        _ ≤ (Good.card : ℝ) * ((T.card : ℝ) * (1 - a / b)) :=
            mul_le_mul_of_nonneg_right hGoodcard (mul_nonneg hTpos.le hab1)
        _ ≤ _ := hcount
