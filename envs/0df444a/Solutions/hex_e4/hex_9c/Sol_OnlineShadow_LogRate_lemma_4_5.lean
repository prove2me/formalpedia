-- Prove2me | solution 1 for OnlineShadow.LogRate.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:30:28.748817+00:00
-- url     : https://prove2.me/submissions/ff7f99c7-0324-4ee0-93c2-be1fffb764ea

import Mathlib
import Definitions.hex_74.hex_4f.Def_ShadowTomography_UpperBound_IsEffect
import Definitions.hex_34.hex_97.Def_OnlineShadow_LogRate_Xbar
import Definitions.hex_cc.hex_1d.Def_OnlineShadow_LogRate_numberOp
import Definitions.hex_fe.hex_93.Def_OnlineShadow_LogRate_spectralInd
import Definitions.hex_ec.hex_2c.Def_OnlineShadow_LogRate_energy
import Definitions.hex_3c.hex_0b.Def_OnlineShadow_LogRate_logistic
import Definitions.hex_07.hex_c0.Def_OnlineShadow_LogRate_IsLowTest
import Definitions.hex_4c.hex_9b.Def_OnlineShadow_LogRate_IsHighTest
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

set_option autoImplicit false

open PlanckThermal

namespace ChiAux

variable {d : Type} [Fintype d] [DecidableEq d]

/-- `U diag(f) U†`. -/
noncomputable def cd (U : Matrix d d ℂ) (f : d → ℂ) : Matrix d d ℂ := U * diagonal f * Uᴴ

lemma unitary_mul_conj {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) : U * Uᴴ = 1 := by
  have := Matrix.mem_unitaryGroup_iff.mp hU
  simpa [Matrix.star_eq_conjTranspose] using this

lemma conj_mul_unitary {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) : Uᴴ * U = 1 := by
  have := Matrix.mem_unitaryGroup_iff'.mp hU
  simpa [Matrix.star_eq_conjTranspose] using this

lemma cd_mul {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (f g : d → ℂ) :
    cd U f * cd U g = cd U (fun i => f i * g i) := by
  unfold cd
  calc U * diagonal f * Uᴴ * (U * diagonal g * Uᴴ)
      = U * diagonal f * (Uᴴ * U) * diagonal g * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i => f i * g i) * Uᴴ := by
        rw [conj_mul_unitary hU, Matrix.mul_one, Matrix.mul_assoc U (diagonal f),
          diagonal_mul_diagonal]

lemma cd_add (U : Matrix d d ℂ) (f g : d → ℂ) :
    cd U f + cd U g = cd U (fun i => f i + g i) := by
  unfold cd
  rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]

lemma cd_sub (U : Matrix d d ℂ) (f g : d → ℂ) :
    cd U f - cd U g = cd U (fun i => f i - g i) := by
  unfold cd
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]

lemma cd_smul (U : Matrix d d ℂ) (c : ℂ) (f : d → ℂ) :
    c • cd U f = cd U (fun i => c * f i) := by
  unfold cd
  have h : diagonal (fun i => c * f i) = c • diagonal f := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [diagonal_apply_ne _ hij]
  rw [h, Matrix.mul_smul, Matrix.smul_mul]

lemma cd_neg (U : Matrix d d ℂ) (f : d → ℂ) : -cd U f = cd U (fun i => -f i) := by
  unfold cd
  have h : diagonal (fun i => -f i) = -diagonal f := by
    rw [← diagonal_neg]
  rw [h, Matrix.mul_neg, Matrix.neg_mul]

lemma cd_conjTranspose (U : Matrix d d ℂ) (f : d → ℂ) :
    (cd U f)ᴴ = cd U (fun i => star (f i)) := by
  unfold cd
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
    Matrix.mul_assoc]
  rfl

lemma cd_trace {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (f : d → ℂ) :
    (cd U f).trace = ∑ i, f i := by
  unfold cd
  rw [Matrix.trace_mul_cycle, conj_mul_unitary hU, Matrix.one_mul, trace_diagonal]

lemma cd_exp {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (f : d → ℂ) :
    NormedSpace.exp (cd U f) = cd U (fun i => Complex.exp (f i)) := by
  unfold cd
  have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv (unitary_mul_conj hU)
  have hunit : IsUnit U := ⟨⟨U, Uᴴ, unitary_mul_conj hU, conj_mul_unitary hU⟩, rfl⟩
  rw [← hinv, Matrix.exp_conj U _ hunit, Matrix.exp_diagonal, Pi.exp_def]
  congr 2
  ext i
  rw [Complex.exp_eq_exp_ℂ]

lemma gibbs_cd {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (β : ℝ) (g : d → ℝ) :
    gibbs β (cd U (fun i => (g i : ℂ))) =
      cd U (fun i => ((Real.exp (-β * g i) / ∑ j, Real.exp (-β * g j) : ℝ) : ℂ)) := by
  unfold gibbs
  have h1 : -((β : ℂ) • cd U (fun i => (g i : ℂ))) = cd U (fun i => ((-β * g i : ℝ) : ℂ)) := by
    rw [cd_smul, cd_neg]
    congr 1
    ext i
    push_cast
    ring
  rw [h1, cd_exp hU, cd_trace hU, cd_smul]
  congr 1
  ext i
  push_cast
  rw [div_eq_inv_mul]

lemma cd_nonneg (U : Matrix d d ℂ) (g : d → ℝ) (hg : ∀ i, 0 ≤ g i) :
    0 ≤ cd U (fun i => (g i : ℂ)) := by
  rw [Matrix.nonneg_iff_posSemidef]
  unfold cd
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  exact_mod_cast hg i

lemma cd_sqrt {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (g : d → ℝ) (hg : ∀ i, 0 ≤ g i) :
    CFC.sqrt (cd U (fun i => (g i : ℂ))) = cd U (fun i => ((Real.sqrt (g i) : ℝ) : ℂ)) := by
  apply CFC.sqrt_unique
  · rw [cd_mul hU]
    congr 1
    ext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hg i)]
  · exact cd_nonneg U _ (fun i => Real.sqrt_nonneg _)

lemma traceNorm_cd {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (g : d → ℝ)
    (hg : ∀ i, 0 ≤ g i) :
    WildeQIT.traceNorm (cd U (fun i => (g i : ℂ))) = ∑ i, g i := by
  unfold WildeQIT.traceNorm
  rw [cd_conjTranspose, cd_mul hU]
  have h : (fun i => star ((g i : ℂ)) * (g i : ℂ)) = fun i => ((g i * g i : ℝ) : ℂ) := by
    ext i
    simp
  rw [h, cd_sqrt hU _ (fun i => mul_self_nonneg _), cd_trace hU]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_re, Real.sqrt_mul_self (hg i)]

lemma cd_isHermitian (U : Matrix d d ℂ) (g : d → ℝ) : (cd U (fun i => (g i : ℂ))).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [cd_conjTranspose]
  congr 1
  ext i
  simp

lemma rayleigh_cd (U : Matrix d d ℂ) (g : d → ℝ) (v : d → ℂ) :
    (star v ⬝ᵥ (cd U (fun i => (g i : ℂ)) *ᵥ v)).re = ∑ i, g i * ‖(Uᴴ *ᵥ v) i‖ ^ 2 := by
  unfold cd
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have h : star v ᵥ* U = star (Uᴴ *ᵥ v) := by
    rw [Matrix.star_mulVec, conjTranspose_conjTranspose]
  rw [h]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, Complex.re_ofReal_mul]
  congr 1
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma cd_one (U : Matrix d d ℂ) (hU : U ∈ unitaryGroup d ℂ) :
    cd U (fun _ => ((1 : ℝ) : ℂ)) = 1 := by
  unfold cd
  simp only [Complex.ofReal_one]
  rw [show (diagonal fun _ : d => (1 : ℂ)) = 1 from rfl, Matrix.mul_one, unitary_mul_conj hU]

lemma unit_sum (U : Matrix d d ℂ) (hU : U ∈ unitaryGroup d ℂ) (v : d → ℂ)
    (hv : star v ⬝ᵥ v = 1) : ∑ i, ‖(Uᴴ *ᵥ v) i‖ ^ 2 = 1 := by
  have h := rayleigh_cd U (fun _ => 1) v
  rw [cd_one U hU, Matrix.one_mulVec, hv] at h
  simpa using h.symm

/-- The `i`-th column of `U`. -/
lemma col_props (U : Matrix d d ℂ) (hU : U ∈ unitaryGroup d ℂ) (i : d) :
    star (U *ᵥ Pi.single i 1) ⬝ᵥ (U *ᵥ Pi.single i 1) = 1 ∧
      Uᴴ *ᵥ (U *ᵥ Pi.single i 1) = Pi.single i 1 := by
  have h2 : Uᴴ *ᵥ (U *ᵥ Pi.single i 1) = Pi.single i 1 := by
    rw [Matrix.mulVec_mulVec, conj_mul_unitary hU, Matrix.one_mulVec]
  refine ⟨?_, h2⟩
  rw [Matrix.dotProduct_mulVec]
  have h : star (U *ᵥ Pi.single i 1) ᵥ* U = star (Pi.single i (1 : ℂ)) := by
    rw [Matrix.star_mulVec, Matrix.vecMul_vecMul, conj_mul_unitary hU, Matrix.vecMul_one]
  rw [h]
  simp [dotProduct, Pi.single_apply]

lemma rayleigh_col (U : Matrix d d ℂ) (hU : U ∈ unitaryGroup d ℂ) (g : d → ℝ) (i : d) :
    g i ∈ rayleighSet (cd U (fun i => (g i : ℂ))) := by
  obtain ⟨h1, h2⟩ := col_props U hU i
  refine ⟨U *ᵥ Pi.single i 1, h1, ?_⟩
  rw [rayleigh_cd, h2]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma seminorm_ind (U : Matrix d d ℂ) (hU : U ∈ unitaryGroup d ℂ) (I₁ : Finset d)
    (hI₁ : I₁.Nonempty) (hI₀ : I₁ᶜ.Nonempty) (c : ℝ) :
    specSeminorm (cd U (fun i => ((if i ∈ I₁ then c else 0 : ℝ) : ℂ))) = |c| := by
  obtain ⟨g, hg⟩ : ∃ g : d → ℝ, g = fun i => if i ∈ I₁ then c else 0 := ⟨_, rfl⟩
  rw [show (fun i => ((if i ∈ I₁ then c else 0 : ℝ) : ℂ)) = fun i => (g i : ℂ) by rw [hg]]
  have hval : ∀ r ∈ rayleighSet (cd U (fun i => (g i : ℂ))),
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r = c * t := by
    rintro r ⟨v, hv, rfl⟩
    refine ⟨∑ i, (if i ∈ I₁ then 1 else 0) * ‖(Uᴴ *ᵥ v) i‖ ^ 2, ?_, ?_, ?_⟩
    · exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
    · calc ∑ i, (if i ∈ I₁ then (1 : ℝ) else 0) * ‖(Uᴴ *ᵥ v) i‖ ^ 2
            ≤ ∑ i, ‖(Uᴴ *ᵥ v) i‖ ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases hi : i ∈ I₁
              · rw [if_pos hi, one_mul]
              · rw [if_neg hi, zero_mul]; positivity
        _ = 1 := unit_sum U hU v hv
    · rw [rayleigh_cd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hg]
      beta_reduce
      split_ifs <;> ring
  obtain ⟨i₁, hi₁⟩ := hI₁
  obtain ⟨i₀, hi₀⟩ := hI₀
  have hm1 : c ∈ rayleighSet (cd U (fun i => (g i : ℂ))) := by
    have := rayleigh_col U hU g i₁
    simpa [hg, hi₁] using this
  have hm0 : (0 : ℝ) ∈ rayleighSet (cd U (fun i => (g i : ℂ))) := by
    have := rayleigh_col U hU g i₀
    have hi₀' : i₀ ∉ I₁ := Finset.mem_compl.mp hi₀
    simpa [hg, hi₀'] using this
  unfold specSeminorm lamMax lamMin
  rcases le_total 0 c with hc | hc
  · have hmax : IsGreatest (rayleighSet (cd U (fun i => (g i : ℂ)))) c := by
      refine ⟨hm1, fun r hr => ?_⟩
      obtain ⟨t, ht0, ht1, rfl⟩ := hval r hr
      nlinarith
    have hmin : IsLeast (rayleighSet (cd U (fun i => (g i : ℂ)))) 0 := by
      refine ⟨hm0, fun r hr => ?_⟩
      obtain ⟨t, ht0, ht1, rfl⟩ := hval r hr
      positivity
    rw [hmax.csSup_eq, hmin.csInf_eq, abs_of_nonneg hc, sub_zero]
  · have hmax : IsGreatest (rayleighSet (cd U (fun i => (g i : ℂ)))) 0 := by
      refine ⟨hm0, fun r hr => ?_⟩
      obtain ⟨t, ht0, ht1, rfl⟩ := hval r hr
      nlinarith
    have hmin : IsLeast (rayleighSet (cd U (fun i => (g i : ℂ)))) c := by
      refine ⟨hm1, fun r hr => ?_⟩
      obtain ⟨t, ht0, ht1, rfl⟩ := hval r hr
      nlinarith
    rw [hmax.csSup_eq, hmin.csInf_eq, abs_of_nonpos hc, zero_sub]


lemma cd_apply (U : Matrix d d ℂ) (f : d → ℂ) (i j : d) :
    cd U f i j = ∑ k, U i k * f k * star (U j k) := by
  unfold cd
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma cd_const {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (c : ℂ) :
    cd U (fun _ => c) = c • (1 : Matrix d d ℂ) := by
  unfold cd
  rw [show (diagonal fun _ : d => c) = c • (1 : Matrix d d ℂ) by
    ext i j; by_cases h : i = j
    · subst h; simp
    · simp [diagonal_apply_ne _ h, h]]
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, unitary_mul_conj hU]

lemma cd_pow {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (f : d → ℂ) (n : ℕ) :
    cd U f ^ n = cd U (fun i => f i ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    rw [cd_const hU, one_smul]
  | succ n ih =>
    rw [pow_succ, ih, cd_mul hU]
    simp only [← pow_succ]

lemma aeval_cd {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (q : Polynomial ℝ) :
    Polynomial.aeval (cd U (fun i => (p i : ℂ))) q = cd U (fun i => ((q.eval (p i) : ℝ) : ℂ)) := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    simp only [Polynomial.eval_C]
    rw [cd_const hU]
    rw [show (a • (1 : Matrix d d ℂ)) = ((a : ℂ) • (1 : Matrix d d ℂ)) from by
      rw [← Complex.coe_smul]]
  | add q₁ q₂ h₁ h₂ =>
    rw [map_add, h₁, h₂, cd_add]
    congr 1
    ext i
    simp
  | monomial n a _ =>
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, cd_pow hU,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul,
      show (a • cd U fun i => (p i : ℂ) ^ (n + 1)) = ((a : ℂ) • cd U fun i => (p i : ℂ) ^ (n + 1))
        from by rw [← Complex.coe_smul], cd_smul]
    congr 1
    ext i
    simp

lemma spectrum_cd {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) :
    spectrum ℝ (cd U (fun i => (p i : ℂ))) ⊆ Set.range p := by
  intro x hx
  have hx' : (algebraMap ℝ ℂ x) ∈ spectrum ℂ (cd U (fun i => (p i : ℂ))) :=
    (spectrum.algebraMap_mem_iff ℂ).mpr hx
  have hconj : spectrum ℂ (cd U (fun i => (p i : ℂ))) =
      spectrum ℂ (diagonal (fun i => (p i : ℂ))) := by
    unfold cd
    have := Unitary.spectrum_star_right_conjugate (R := ℂ)
      (a := diagonal (fun i => (p i : ℂ))) (U := ⟨U, hU⟩)
    simpa [Matrix.star_eq_conjTranspose] using this
  rw [hconj, spectrum_diagonal] at hx'
  obtain ⟨i, hi⟩ := hx'
  refine ⟨i, ?_⟩
  have : ((p i : ℝ) : ℂ) = ((x : ℝ) : ℂ) := by simpa using hi
  exact_mod_cast this

lemma cfc_cd {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (f : ℝ → ℝ) :
    cfc f (cd U (fun i => (p i : ℂ))) = cd U (fun i => ((f (p i) : ℝ) : ℂ)) := by
  have hA : IsSelfAdjoint (cd U (fun i => (p i : ℂ))) := cd_isHermitian U p
  let S : Finset ℝ := Finset.univ.image p
  let q : Polynomial ℝ := Lagrange.interpolate S id f
  have hq : ∀ x ∈ S, q.eval x = f x := fun x hx =>
    Lagrange.eval_interpolate_at_node (r := f) (Set.injOn_id _) hx
  have hcong : (spectrum ℝ (cd U (fun i => (p i : ℂ)))).EqOn f q.eval := by
    intro x hx
    obtain ⟨i, rfl⟩ := spectrum_cd hU p hx
    exact (hq (p i) (Finset.mem_image_of_mem p (Finset.mem_univ i))).symm
  rw [cfc_congr hcong, cfc_polynomial q _ hA, aeval_cd hU]
  congr 1
  ext i
  rw [hq (p i) (Finset.mem_image_of_mem p (Finset.mem_univ i))]

lemma cd_posDef {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (hp : ∀ i, 0 < p i) :
    (cd U (fun i => (p i : ℂ))).PosDef := by
  unfold cd
  have h := Matrix.PosDef.conjTranspose_mul_mul_same (B := Uᴴ)
    (A := diagonal (fun i => (p i : ℂ)))
    (Matrix.posDef_diagonal_iff.mpr (fun i => by exact_mod_cast hp i))
    (by
      intro x y hxy
      have := congrArg (fun v => U *ᵥ v) hxy
      simpa [Matrix.mulVec_mulVec, unitary_mul_conj hU] using this)
  simpa [conjTranspose_conjTranspose] using h

lemma cd_quad_col {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (g : d → ℂ) (i : d) :
    star (U *ᵥ Pi.single i 1) ⬝ᵥ (cd U g *ᵥ (U *ᵥ Pi.single i 1)) = g i := by
  have h2 : Uᴴ *ᵥ (U *ᵥ Pi.single i 1) = Pi.single i 1 := by
    rw [Matrix.mulVec_mulVec, conj_mul_unitary hU, Matrix.one_mulVec]
  have hv : cd U g *ᵥ (U *ᵥ Pi.single i 1) = U *ᵥ (diagonal g *ᵥ Pi.single i 1) := by
    unfold cd
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h2]
  have h : star (U *ᵥ Pi.single i 1) ᵥ* U = star (Pi.single i (1 : ℂ)) := by
    rw [Matrix.star_mulVec, Matrix.vecMul_vecMul, conj_mul_unitary hU, Matrix.vecMul_one]
  rw [hv, Matrix.dotProduct_mulVec, h]
  simp [dotProduct, Pi.single_apply, mulVec_diagonal]


end ChiAux

namespace L35Aux

open OptimalSpectrum.Entangled ChiAux

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

lemma kron_mul (H H' : Fin n → Matrix ι ι ℂ) :
    kronFamily H * kronFamily H' = kronFamily (fun i => H i * H' i) := by
  ext x y
  simp only [kronFamily, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.prod_mul_distrib]

lemma kron_conjTranspose (H : Fin n → Matrix ι ι ℂ) :
    (kronFamily H)ᴴ = kronFamily (fun i => (H i)ᴴ) := by
  ext x y
  simp only [kronFamily, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [star_prod]

lemma kron_one : kronFamily (fun _ : Fin n => (1 : Matrix ι ι ℂ)) = 1 := by
  ext x y
  simp only [kronFamily, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hcon; push Not at hcon; exact h (funext hcon)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma copyOp_mul (j : Fin n) (M M' : Matrix ι ι ℂ) :
    copyOp j M * copyOp j M' = copyOp j (M * M') := by
  unfold copyOp
  rw [kron_mul]
  congr 1
  funext i
  split_ifs <;> simp

lemma copyOp_comm (j k : Fin n) (hjk : j ≠ k) (M M' : Matrix ι ι ℂ) :
    copyOp j M * copyOp k M' = copyOp k M' * copyOp j M := by
  unfold copyOp
  rw [kron_mul, kron_mul]
  congr 1
  funext i
  by_cases hj : i = j
  · subst hj; simp [hjk]
  · by_cases hk : i = k
    · subst hk; simp [hj]
    · simp [hj, hk]

lemma copyOp_conjTranspose (j : Fin n) (M : Matrix ι ι ℂ) :
    (copyOp j M)ᴴ = copyOp j Mᴴ := by
  unfold copyOp
  rw [kron_conjTranspose]
  congr 1
  funext i
  split_ifs <;> simp

lemma copyOp_one (j : Fin n) : copyOp j (1 : Matrix ι ι ℂ) = 1 := by
  unfold copyOp
  rw [← kron_one]
  congr 1
  funext i
  split_ifs <;> rfl

lemma copyOp_apply (j : Fin n) (M : Matrix ι ι ℂ) (x y : Fin n → ι) :
    copyOp j M x y = M (x j) (y j) * ∏ i ∈ Finset.univ.erase j, (1 : Matrix ι ι ℂ) (x i) (y i) := by
  unfold copyOp kronFamily
  rw [Matrix.of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [eq_self_iff_true, if_true]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  simp only [if_neg (Finset.ne_of_mem_erase hi)]

lemma copyOp_add (j : Fin n) (M M' : Matrix ι ι ℂ) :
    copyOp j (M + M') = copyOp j M + copyOp j M' := by
  ext x y; rw [Matrix.add_apply, copyOp_apply, copyOp_apply, copyOp_apply, Matrix.add_apply]; ring

lemma copyOp_sub (j : Fin n) (M M' : Matrix ι ι ℂ) :
    copyOp j (M - M') = copyOp j M - copyOp j M' := by
  ext x y; rw [Matrix.sub_apply, copyOp_apply, copyOp_apply, copyOp_apply, Matrix.sub_apply]; ring

lemma copyOp_smul (j : Fin n) (c : ℂ) (M : Matrix ι ι ℂ) :
    copyOp j (c • M) = c • copyOp j M := by
  ext x y; rw [Matrix.smul_apply, copyOp_apply, copyOp_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul]; ring

/-- `copyOp j M` is `M ⊗ 1` after splitting off slot `j`. -/
lemma copyOp_eq_submatrix (j : Fin n) (M : Matrix ι ι ℂ) :
    copyOp j M = (M ⊗ₖ (1 : Matrix ({i // i ≠ j} → ι) ({i // i ≠ j} → ι) ℂ)).submatrix
      (Equiv.piSplitAt j (fun _ => ι)) (Equiv.piSplitAt j (fun _ => ι)) := by
  ext x y
  rw [copyOp_apply, Matrix.submatrix_apply, Matrix.kronecker_apply]
  congr 1
  rw [Matrix.one_apply]
  by_cases h : ∀ i, i ≠ j → x i = y i
  · have e : (Equiv.piSplitAt j (fun _ => ι) x).2 = (Equiv.piSplitAt j (fun _ => ι) y).2 := by
      funext k
      exact h k.1 k.2
    rw [if_pos e]
    apply Finset.prod_eq_one
    intro i hi
    rw [Matrix.one_apply, if_pos (h i (Finset.ne_of_mem_erase hi))]
  · push Not at h
    obtain ⟨i, hij, hi⟩ := h
    have e : ¬ (Equiv.piSplitAt j (fun _ => ι) x).2 = (Equiv.piSplitAt j (fun _ => ι) y).2 := by
      intro e
      exact hi (congrFun e ⟨i, hij⟩)
    rw [if_neg e]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩) (by simp [hi])

lemma copyOp_posSemidef (j : Fin n) {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    (copyOp j M).PosSemidef := by
  rw [copyOp_eq_submatrix]
  exact (posSemidef_submatrix_equiv _).mpr (hM.kronecker Matrix.PosSemidef.one)


/-! ### Norms of vectors -/

section Norms

variable {κ : Type} [Fintype κ]

/-- Euclidean norm of a vector. -/
noncomputable def nrm (w : κ → ℂ) : ℝ := ‖(WithLp.toLp 2 w : EuclideanSpace ℂ κ)‖

lemma nrm_sq (w : κ → ℂ) : nrm w ^ 2 = (star w ⬝ᵥ w).re := by
  unfold nrm
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]

lemma nrm_nonneg (w : κ → ℂ) : 0 ≤ nrm w := norm_nonneg _

lemma nrm_add_le (u w : κ → ℂ) : nrm (u + w) ≤ nrm u + nrm w := by
  unfold nrm
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

lemma nrm_sum_le {J : Type} (s : Finset J) (w : J → κ → ℂ) :
    nrm (∑ j ∈ s, w j) ≤ ∑ j ∈ s, nrm (w j) := by
  unfold nrm
  rw [WithLp.toLp_sum]
  exact norm_sum_le _ _

lemma nrm_smul (c : ℂ) (w : κ → ℂ) : nrm (c • w) = ‖c‖ * nrm w := by
  unfold nrm
  rw [WithLp.toLp_smul, norm_smul]

lemma dot_self_eq (w : κ → ℂ) : star w ⬝ᵥ w = ((nrm w ^ 2 : ℝ) : ℂ) := by
  rw [nrm_sq]
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    simp only [dotProduct, Pi.star_apply, Complex.im_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
    simp

end Norms

/-- A contraction acting on one slot is a contraction. -/
lemma copyOp_contr (j : Fin n) {X : Matrix ι ι ℂ} (hX : (1 - Xᴴ * X).PosSemidef)
    (v : (Fin n → ι) → ℂ) : nrm (copyOp j X *ᵥ v) ≤ nrm v := by
  have h1 := (copyOp_posSemidef j hX).dotProduct_mulVec_nonneg v
  rw [copyOp_sub, copyOp_one, ← copyOp_mul, ← copyOp_conjTranspose, Matrix.sub_mulVec,
    Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.star_mulVec, dot_self_eq, dot_self_eq] at h1
  have h2 : nrm (copyOp j X *ᵥ v) ^ 2 ≤ nrm v ^ 2 := by
    have := (Complex.nonneg_iff.mp h1).1
    rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at this
    linarith
  exact (pow_le_pow_iff_left₀ (nrm_nonneg _) (nrm_nonneg _) two_ne_zero).mp h2


lemma cs {κ' : Type} [Fintype κ'] (u v : κ' → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ (star u ⬝ᵥ u).re * (star v ⬝ᵥ v).re := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
  have hu : ‖(WithLp.toLp 2 u : EuclideanSpace ℂ κ')‖ ^ 2 = (star u ⬝ᵥ u).re := by
    rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]; rfl
  have hv : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ κ')‖ ^ 2 = (star v ⬝ᵥ v).re := by
    rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]; rfl
  rw [← hu, ← hv, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

lemma herm_quad_real {κ : Type} [Fintype κ] {M : Matrix κ κ ℂ} (hM : M.IsHermitian)
    (v : κ → ℂ) : star v ⬝ᵥ (M *ᵥ v) = (((star v ⬝ᵥ (M *ᵥ v)).re : ℝ) : ℂ) := by
  have h : star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (M *ᵥ v) := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (congrFun hM i) j
    rw [Matrix.conjTranspose_apply] at this
    rw [this]; ring
  rw [Complex.star_def] at h
  exact (Complex.conj_eq_iff_re.mp h).symm

/-! ### The one-slot operators -/

section Single

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- `|ψ⟩⟨ψ|`. -/
def projM (ψ : κ → ℂ) : Matrix κ κ ℂ := fun x y => ψ x * star (ψ y)

lemma projM_mulVec (ψ v : κ → ℂ) : projM ψ *ᵥ v = (star ψ ⬝ᵥ v) • ψ := by
  ext x
  simp only [projM, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

lemma projM_conjTranspose (ψ : κ → ℂ) : (projM ψ)ᴴ = projM ψ := by
  ext x y
  simp [projM, Matrix.conjTranspose_apply, mul_comm]

lemma projM_mul_self (ψ : κ → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) : projM ψ * projM ψ = projM ψ := by
  ext x y
  simp only [projM, Matrix.mul_apply]
  have : ∑ z, ψ x * star (ψ z) * (ψ z * star (ψ y)) = ψ x * star (ψ y) * (star ψ ⬝ᵥ ψ) := by
    simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [this, hψ, mul_one]

lemma projM_psd (ψ : κ → ℂ) : (projM ψ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · exact projM_conjTranspose ψ
  · intro v
    rw [projM_mulVec, dotProduct_smul, smul_eq_mul]
    have : star v ⬝ᵥ ψ = star (star ψ ⬝ᵥ v) := by
      rw [Matrix.star_dotProduct]
    rw [this, Complex.star_def, Complex.mul_conj]
    exact_mod_cast Complex.normSq_nonneg _

lemma compl_psd (ψ : κ → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) : (1 - projM ψ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_one, projM_conjTranspose]
  · intro v
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, projM_mulVec, dotProduct_smul,
      smul_eq_mul]
    have h1 : star v ⬝ᵥ ψ = star (star ψ ⬝ᵥ v) := by
      rw [Matrix.star_dotProduct]
    rw [h1, Complex.star_def, Complex.mul_conj, dot_self_eq]
    have hcs := cs ψ v
    rw [hψ, Complex.one_re, one_mul, ← nrm_sq] at hcs
    rw [Complex.normSq_eq_norm_sq, ← Complex.ofReal_sub]
    exact_mod_cast sub_nonneg.mpr hcs

end Single


lemma projM_sandwich {κ : Type} [Fintype κ] (ψ : κ → ℂ) (M : Matrix κ κ ℂ) :
    projM ψ * M * projM ψ = (star ψ ⬝ᵥ (M *ᵥ ψ)) • projM ψ := by
  ext x y
  simp only [projM, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, mulVec,
    Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
  ring

section Bop

variable {d r : ℕ}

/-- `A ⊗ 1_R`. -/
abbrev Aop (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ :=
  A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)

lemma Aop_psd {A : Matrix (Fin d) (Fin d) ℂ} (hA : ShadowTomography.UpperBound.IsEffect A) :
    (Aop (r := r) A).PosSemidef :=
  hA.1.kronecker Matrix.PosSemidef.one

lemma Aop_compl_psd {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : ShadowTomography.UpperBound.IsEffect A) : (1 - Aop (r := r) A).PosSemidef := by
  have := hA.2.kronecker (Matrix.PosSemidef.one : (1 : Matrix (Fin r) (Fin r) ℂ).PosSemidef)
  have e : (1 - A) ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ) = 1 - Aop (r := r) A := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.kronecker_apply, Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hij : i = j <;> by_cases hab : a = b <;> simp [hij, hab]
  rw [← e]
  exact this

lemma quad_Aop (A : Matrix (Fin d) (Fin d) ℂ) (ψ : Fin d × Fin r → ℂ) :
    star ψ ⬝ᵥ (Aop A *ᵥ ψ) = (A * OnlineShadow.LogRate.marginal ψ).trace := by
  simp only [dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    OnlineShadow.LogRate.marginal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  ring


lemma Aop_herm (A : Matrix (Fin d) (Fin d) ℂ) (hA : ShadowTomography.UpperBound.IsEffect A) :
    (Aop (r := r) A).IsHermitian := (Aop_psd hA).1

/-- `μ = Re Tr(Aρ)`. -/
noncomputable def mu (A : Matrix (Fin d) (Fin d) ℂ) (ψ : Fin d × Fin r → ℂ) : ℝ :=
  ((A * OnlineShadow.LogRate.marginal ψ).trace).re

lemma quad_Aop_mu (A : Matrix (Fin d) (Fin d) ℂ) (hA : ShadowTomography.UpperBound.IsEffect A)
    (ψ : Fin d × Fin r → ℂ) : star ψ ⬝ᵥ (Aop A *ᵥ ψ) = ((mu A ψ : ℝ) : ℂ) := by
  rw [herm_quad_real (Aop_herm A hA) ψ, quad_Aop]
  rfl

lemma mu_nonneg (A : Matrix (Fin d) (Fin d) ℂ) (hA : ShadowTomography.UpperBound.IsEffect A)
    (ψ : Fin d × Fin r → ℂ) : 0 ≤ mu A ψ := by
  have h := (Aop_psd (r := r) hA).dotProduct_mulVec_nonneg ψ
  rw [quad_Aop_mu A hA] at h
  exact_mod_cast h

lemma mu_le_one (A : Matrix (Fin d) (Fin d) ℂ) (hA : ShadowTomography.UpperBound.IsEffect A)
    (ψ : Fin d × Fin r → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) : mu A ψ ≤ 1 := by
  have h := (Aop_compl_psd (r := r) hA).dotProduct_mulVec_nonneg ψ
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, quad_Aop_mu A hA, hψ] at h
  have := (Complex.nonneg_iff.mp h).1
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at this
  linarith

/-- `B = A ⊗ 1 − μ`. -/
noncomputable def Bm (A : Matrix (Fin d) (Fin d) ℂ) (ψ : Fin d × Fin r → ℂ) :
    Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ :=
  Aop A - ((mu A ψ : ℝ) : ℂ) • 1

lemma Bm_herm (A : Matrix (Fin d) (Fin d) ℂ) (hA : ShadowTomography.UpperBound.IsEffect A)
    (ψ : Fin d × Fin r → ℂ) : (Bm A ψ).IsHermitian := by
  unfold Bm
  refine (Aop_herm A hA).sub ?_
  rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def,
    Complex.conj_ofReal]

lemma Bm_contr (A : Matrix (Fin d) (Fin d) ℂ) (hA : ShadowTomography.UpperBound.IsEffect A)
    (ψ : Fin d × Fin r → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    (1 - (Bm A ψ)ᴴ * Bm A ψ).PosSemidef := by
  have hH := Aop_herm (r := r) A hA
  obtain ⟨W, hW, a, ha⟩ : ∃ W : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ,
      W ∈ unitaryGroup (Fin d × Fin r) ℂ ∧ ∃ a : Fin d × Fin r → ℝ,
      Aop (r := r) A = cd W (fun k => (a k : ℂ)) := by
    refine ⟨hH.eigenvectorUnitary, hH.eigenvectorUnitary.2, hH.eigenvalues, ?_⟩
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have ha0 : ∀ k, 0 ≤ a k := by
    intro k
    have h1 := (Aop_psd (r := r) hA).dotProduct_mulVec_nonneg (W *ᵥ Pi.single k 1)
    rw [ha, cd_quad_col hW] at h1
    exact_mod_cast h1
  have ha1 : ∀ k, a k ≤ 1 := by
    intro k
    have h1 := (Aop_compl_psd (r := r) hA).dotProduct_mulVec_nonneg (W *ᵥ Pi.single k 1)
    rw [ha, ← cd_one W hW, cd_sub, cd_quad_col hW] at h1
    have := (Complex.nonneg_iff.mp h1).1
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at this
    linarith
  have hμ0 := mu_nonneg A hA ψ
  have hμ1 := mu_le_one A hA ψ hψ
  have hB : Bm A ψ = cd W (fun k => ((a k - mu A ψ : ℝ) : ℂ)) := by
    unfold Bm
    rw [ha, ← cd_const hW, cd_sub]
    congr 1
    funext k
    push_cast
    ring
  rw [(Bm_herm A hA ψ).eq, hB, cd_mul hW, ← cd_one W hW, cd_sub]
  rw [← Matrix.nonneg_iff_posSemidef]
  have := cd_nonneg W (fun k => 1 - (a k - mu A ψ) ^ 2) (fun k => by
    have h1 := ha0 k; have h2 := ha1 k
    nlinarith)
  convert this using 2
  funext k
  push_cast
  ring

lemma PBP_zero (A : Matrix (Fin d) (Fin d) ℂ) (hA : ShadowTomography.UpperBound.IsEffect A)
    (ψ : Fin d × Fin r → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    projM ψ * Bm A ψ * projM ψ = 0 := by
  rw [projM_sandwich]
  have : star ψ ⬝ᵥ (Bm A ψ *ᵥ ψ) = 0 := by
    unfold Bm
    rw [Matrix.sub_mulVec, dotProduct_sub, quad_Aop_mu A hA, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, hψ, smul_eq_mul, mul_one, sub_self]
  rw [this, zero_smul]

lemma B_decomp (A : Matrix (Fin d) (Fin d) ℂ) (hA : ShadowTomography.UpperBound.IsEffect A)
    (ψ : Fin d × Fin r → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    Bm A ψ = (1 - projM ψ) * Bm A ψ * projM ψ + Bm A ψ * (1 - projM ψ) := by
  have h := PBP_zero A hA ψ hψ
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, h, sub_zero, Matrix.mul_sub, Matrix.mul_one]
  abel

end Bop


/-! ### The abstract estimate -/

section Abstract

variable {κ : Type} [Fintype κ]

lemma dot_mulVec_conj (M : Matrix κ κ ℂ) (u w : κ → ℂ) :
    star (M *ᵥ u) ⬝ᵥ w = star u ⬝ᵥ (Mᴴ *ᵥ w) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]

lemma sum_cs (m : ℕ) (f : Fin m → ℝ) : (∑ j, f j) ^ 2 ≤ m * ∑ j, f j ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at this
  linarith

lemma abstract_bound (m : ℕ) (X R Qo : Fin m → Matrix κ κ ℂ)
    (h1 : ∀ j v, nrm (X j *ᵥ v) ≤ nrm v)
    (h2 : ∀ j v, nrm ((X j)ᴴ *ᵥ v) ≤ nrm (Qo j *ᵥ v))
    (h3 : ∀ j v, nrm (R j *ᵥ v) ≤ nrm (Qo j *ᵥ v))
    (h4 : ∀ j k, j ≠ k → (X j)ᴴ * X k = X k * (X j)ᴴ) (v : κ → ℂ) :
    nrm ((∑ j, (X j + R j)) *ᵥ v) ^ 2 ≤
      4 * m * (∑ j, nrm (Qo j *ᵥ v) ^ 2 + nrm v ^ 2) := by
  set S := ∑ j, nrm (Qo j *ᵥ v) ^ 2 with hS
  set T := ∑ j, nrm (Qo j *ᵥ v) with hT
  set V := nrm v ^ 2 with hV
  have hTS : T ^ 2 ≤ m * S := sum_cs m _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hV0 : 0 ≤ V := sq_nonneg _
  -- the `R` part
  have hRv : nrm ((∑ j, R j) *ᵥ v) ≤ T := by
    rw [Matrix.sum_mulVec]
    exact (nrm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h3 j v)
  -- the `X` part
  have hXv : nrm ((∑ j, X j) *ᵥ v) ^ 2 ≤ m * S + m * V := by
    have hdiag : ∀ j k, star (X j *ᵥ v) ⬝ᵥ (X k *ᵥ v) =
        star ((X k)ᴴ *ᵥ v) ⬝ᵥ ((X j)ᴴ *ᵥ v) +
          if j = k then star (X j *ᵥ v) ⬝ᵥ (X j *ᵥ v) - star ((X j)ᴴ *ᵥ v) ⬝ᵥ ((X j)ᴴ *ᵥ v)
          else 0 := by
      intro j k
      by_cases hjk : j = k
      · subst hjk; rw [if_pos rfl]; ring
      · rw [if_neg hjk, add_zero, dot_mulVec_conj, Matrix.mulVec_mulVec, h4 j k hjk,
          ← Matrix.mulVec_mulVec, dot_mulVec_conj, conjTranspose_conjTranspose]
    have hsum : star ((∑ j, X j) *ᵥ v) ⬝ᵥ ((∑ j, X j) *ᵥ v) =
        star ((∑ j, (X j)ᴴ) *ᵥ v) ⬝ᵥ ((∑ j, (X j)ᴴ) *ᵥ v) +
          ∑ j, (star (X j *ᵥ v) ⬝ᵥ (X j *ᵥ v) - star ((X j)ᴴ *ᵥ v) ⬝ᵥ ((X j)ᴴ *ᵥ v)) := by
      have e1 : star ((∑ j, X j) *ᵥ v) ⬝ᵥ ((∑ j, X j) *ᵥ v) =
          ∑ x, ∑ i, star (X i *ᵥ v) ⬝ᵥ (X x *ᵥ v) := by
        simp only [Matrix.sum_mulVec, star_sum, sum_dotProduct, dotProduct_sum]
      have e2 : star ((∑ j, (X j)ᴴ) *ᵥ v) ⬝ᵥ ((∑ j, (X j)ᴴ) *ᵥ v) =
          ∑ x, ∑ i, star ((X i)ᴴ *ᵥ v) ⬝ᵥ ((X x)ᴴ *ᵥ v) := by
        simp only [Matrix.sum_mulVec, star_sum, sum_dotProduct, dotProduct_sum]
      have e3 : ∀ x, ∑ i, star (X i *ᵥ v) ⬝ᵥ (X x *ᵥ v) =
          ∑ i, star ((X x)ᴴ *ᵥ v) ⬝ᵥ ((X i)ᴴ *ᵥ v) +
            (star (X x *ᵥ v) ⬝ᵥ (X x *ᵥ v) - star ((X x)ᴴ *ᵥ v) ⬝ᵥ ((X x)ᴴ *ᵥ v)) := by
        intro x
        rw [Finset.sum_congr rfl fun i _ => hdiag i x, Finset.sum_add_distrib,
          Finset.sum_ite_eq', if_pos (Finset.mem_univ x)]
      have e4 : ∑ x, ∑ i, star ((X x)ᴴ *ᵥ v) ⬝ᵥ ((X i)ᴴ *ᵥ v) =
          ∑ x, ∑ i, star ((X i)ᴴ *ᵥ v) ⬝ᵥ ((X x)ᴴ *ᵥ v) :=
        Finset.sum_comm
      rw [e1, e2, Finset.sum_congr rfl fun x _ => e3 x, Finset.sum_add_distrib, e4]
    rw [dot_self_eq, dot_self_eq] at hsum
    simp only [dot_self_eq] at hsum
    have hre := congrArg Complex.re hsum
    simp only [Complex.ofReal_re, Complex.add_re, Complex.re_sum, Complex.sub_re] at hre
    have hY : nrm ((∑ j, (X j)ᴴ) *ᵥ v) ≤ T := by
      rw [Matrix.sum_mulVec]
      exact (nrm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h2 j v)
    have hY2 : nrm ((∑ j, (X j)ᴴ) *ᵥ v) ^ 2 ≤ T ^ 2 :=
      pow_le_pow_left₀ (nrm_nonneg _) hY 2
    have hD : ∑ j, (nrm (X j *ᵥ v) ^ 2 - nrm ((X j)ᴴ *ᵥ v) ^ 2) ≤ m * V := by
      calc ∑ j, (nrm (X j *ᵥ v) ^ 2 - nrm ((X j)ᴴ *ᵥ v) ^ 2) ≤ ∑ _j : Fin m, V := by
            refine Finset.sum_le_sum fun j _ => ?_
            have := pow_le_pow_left₀ (nrm_nonneg _) (h1 j v) 2
            have := sq_nonneg (nrm ((X j)ᴴ *ᵥ v))
            linarith
        _ = m * V := by simp
    linarith
  -- combine
  have hsplit : (∑ j, (X j + R j)) *ᵥ v = (∑ j, X j) *ᵥ v + (∑ j, R j) *ᵥ v := by
    rw [Finset.sum_add_distrib, Matrix.add_mulVec]
  rw [hsplit]
  have htri := nrm_add_le ((∑ j, X j) *ᵥ v) ((∑ j, R j) *ᵥ v)
  have hx0 := nrm_nonneg ((∑ j, X j) *ᵥ v)
  have hy0 := nrm_nonneg ((∑ j, R j) *ᵥ v)
  have hz0 := nrm_nonneg ((∑ j, X j) *ᵥ v + (∑ j, R j) *ᵥ v)
  have hR2 : nrm ((∑ j, R j) *ᵥ v) ^ 2 ≤ m * S := by
    have := pow_le_pow_left₀ hy0 hRv 2
    linarith
  have hsq : nrm ((∑ j, X j) *ᵥ v + (∑ j, R j) *ᵥ v) ^ 2 ≤
      (nrm ((∑ j, X j) *ᵥ v) + nrm ((∑ j, R j) *ᵥ v)) ^ 2 :=
    pow_le_pow_left₀ hz0 htri 2
  nlinarith [sq_nonneg (nrm ((∑ j, X j) *ᵥ v) - nrm ((∑ j, R j) *ᵥ v))]

end Abstract


/-! ### The concrete operators -/

section Concrete

variable {d r : ℕ} (ψ : Fin d × Fin r → ℂ) (A : Matrix (Fin d) (Fin d) ℂ)

lemma P_contr (hψ : star ψ ⬝ᵥ ψ = 1) : (1 - (projM ψ)ᴴ * projM ψ).PosSemidef := by
  rw [projM_conjTranspose, projM_mul_self ψ hψ]
  exact compl_psd ψ hψ

lemma Q_herm : (1 - projM ψ)ᴴ = 1 - projM ψ := by
  rw [conjTranspose_sub, conjTranspose_one, projM_conjTranspose]

lemma Q_idem (hψ : star ψ ⬝ᵥ ψ = 1) : (1 - projM ψ) * (1 - projM ψ) = 1 - projM ψ := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, projM_mul_self ψ hψ]
  abel

lemma Q_contr (hψ : star ψ ⬝ᵥ ψ = 1) : (1 - (1 - projM ψ)ᴴ * (1 - projM ψ)).PosSemidef := by
  rw [Q_herm, Q_idem ψ hψ, sub_sub_cancel]
  exact projM_psd ψ

variable {n : ℕ}

lemma triple_contr (j : Fin n) {X Y Z : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ}
    (hX : (1 - Xᴴ * X).PosSemidef) (hY : (1 - Yᴴ * Y).PosSemidef)
    (v : (Fin n → Fin d × Fin r) → ℂ) :
    nrm (copyOp j (X * Y * Z) *ᵥ v) ≤ nrm (copyOp j Z *ᵥ v) := by
  rw [← copyOp_mul, ← copyOp_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact (copyOp_contr j hX _).trans (copyOp_contr j hY _)

lemma Xbar_eq (hn : 1 ≤ n) :
    OnlineShadow.LogRate.Xbar ψ n A = ((1 : ℂ) / n) • ∑ j : Fin n, copyOp j (Bm A ψ) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold OnlineShadow.LogRate.Xbar OnlineShadow.LogRate.liftObs Bm
  simp only [copyOp_sub, copyOp_smul, copyOp_one, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_sub]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, div_mul_cancel₀ (1 : ℂ) hn', one_mul]
  rfl

lemma numberOp_eq : OnlineShadow.LogRate.numberOp ψ n = ∑ j : Fin n, copyOp j (1 - projM ψ) := by
  unfold OnlineShadow.LogRate.numberOp OnlineShadow.LogRate.slotProj
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [copyOp_sub, copyOp_one]
  rfl

end Concrete

end L35Aux

open OnlineShadow.LogRate L35Aux OptimalSpectrum.Entangled in
theorem L35Aux.lemma35 {d r : ℕ} (ψ : Fin d × Fin r → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (n : ℕ) (hn : 1 ≤ n)
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : ShadowTomography.UpperBound.IsEffect A) :
    ((((9 : ℝ) / n : ℝ) : ℂ) • (numberOp ψ n + 1) - Xbar ψ n A * Xbar ψ n A).PosSemidef := by
  -- the unit vector
  have hψ1 : star ψ ⬝ᵥ ψ = 1 := by
    have : star ψ ⬝ᵥ ψ = ((∑ x, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    rw [this, hψ, Complex.ofReal_one]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set P := projM ψ with hP
  set Q : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ := 1 - projM ψ with hQ
  set B := Bm A ψ with hB
  have hBh : Bᴴ = B := (Bm_herm A hA ψ).eq
  have hPh : Pᴴ = P := projM_conjTranspose ψ
  have hQh : Qᴴ = Q := Q_herm ψ
  have hPc := P_contr ψ hψ1
  have hQc := Q_contr ψ hψ1
  have hBc := Bm_contr A hA ψ hψ1
  set X : Fin n → Matrix (Fin n → Fin d × Fin r) (Fin n → Fin d × Fin r) ℂ :=
    fun j => copyOp j (Q * B * P) with hX
  set R : Fin n → Matrix (Fin n → Fin d × Fin r) (Fin n → Fin d × Fin r) ℂ :=
    fun j => copyOp j (B * Q) with hR
  set Qo : Fin n → Matrix (Fin n → Fin d × Fin r) (Fin n → Fin d × Fin r) ℂ :=
    fun j => copyOp j Q with hQo
  have hXh : ∀ j, (X j)ᴴ = copyOp j (P * B * Q) := by
    intro j
    simp only [hX]
    rw [copyOp_conjTranspose, conjTranspose_mul, conjTranspose_mul, hPh, hBh, hQh,
      Matrix.mul_assoc]
  have h1 : ∀ j v, nrm (X j *ᵥ v) ≤ nrm v := by
    intro j v
    exact (triple_contr j hQc hBc v).trans (copyOp_contr j hPc v)
  have h2 : ∀ j v, nrm ((X j)ᴴ *ᵥ v) ≤ nrm (Qo j *ᵥ v) := by
    intro j v
    rw [hXh]
    exact triple_contr j hPc hBc v
  have h3 : ∀ j v, nrm (R j *ᵥ v) ≤ nrm (Qo j *ᵥ v) := by
    intro j v
    simp only [hR, hQo]
    rw [← copyOp_mul, ← Matrix.mulVec_mulVec]
    exact copyOp_contr j hBc _
  have h4 : ∀ j k, j ≠ k → (X j)ᴴ * X k = X k * (X j)ᴴ := by
    intro j k hjk
    rw [hXh]
    exact copyOp_comm j k hjk _ _
  have hsumB : ∑ j : Fin n, copyOp j B = ∑ j, (X j + R j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hX, hR]
    rw [← copyOp_add, ← B_decomp A hA ψ hψ1]
  have hXbar : Xbar ψ n A = ((1 : ℂ) / n) • ∑ j, (X j + R j) := by
    rw [Xbar_eq ψ A hn, hsumB]
  have hXbarh : (Xbar ψ n A)ᴴ = Xbar ψ n A := by
    rw [Xbar_eq ψ A hn, conjTranspose_smul, conjTranspose_sum]
    congr 1
    · simp [Complex.star_def]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [copyOp_conjTranspose, hBh]
  have hN : numberOp ψ n = ∑ j, Qo j := numberOp_eq ψ
  have hQq : ∀ j v, star v ⬝ᵥ (Qo j *ᵥ v) = ((nrm (Qo j *ᵥ v) ^ 2 : ℝ) : ℂ) := by
    intro j v
    have : Qo j = (Qo j)ᴴ * Qo j := by
      simp only [hQo]
      rw [copyOp_conjTranspose, copyOp_mul, hQh, hQ, Q_idem ψ hψ1]
    rw [← dot_self_eq, dot_mulVec_conj, Matrix.mulVec_mulVec, ← this]
  have hNh : (numberOp ψ n)ᴴ = numberOp ψ n := by
    rw [hN, conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hQo]
    rw [copyOp_conjTranspose, hQh]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_add, hNh,
      conjTranspose_one, conjTranspose_mul, hXbarh, Complex.star_def, Complex.conj_ofReal]
  · intro v
    have hbound := abstract_bound n X R Qo h1 h2 h3 h4 v
    set S := ∑ j, nrm (Qo j *ᵥ v) ^ 2 with hS
    have hform : star v ⬝ᵥ (((((9 : ℝ) / n : ℝ) : ℂ) • (numberOp ψ n + 1) -
        Xbar ψ n A * Xbar ψ n A) *ᵥ v) =
        (((9 / n) * (S + nrm v ^ 2) - nrm (Xbar ψ n A *ᵥ v) ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
        Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      have e1 : star v ⬝ᵥ (Xbar ψ n A *ᵥ (Xbar ψ n A *ᵥ v)) =
          ((nrm (Xbar ψ n A *ᵥ v) ^ 2 : ℝ) : ℂ) := by
        rw [← dot_self_eq, dot_mulVec_conj, hXbarh]
      have e2 : star v ⬝ᵥ (numberOp ψ n *ᵥ v) = ((S : ℝ) : ℂ) := by
        rw [hN, Matrix.sum_mulVec, dotProduct_sum, hS, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun j _ => hQq j v
      rw [e1, e2, dot_self_eq, smul_eq_mul]
      push_cast
      ring
    rw [hform]
    have hXv : nrm (Xbar ψ n A *ᵥ v) ^ 2 ≤ 4 / n * (S + nrm v ^ 2) := by
      rw [hXbar, Matrix.smul_mulVec, nrm_smul, mul_pow]
      have hc : ‖(1 : ℂ) / n‖ ^ 2 = 1 / (n : ℝ) ^ 2 := by
        rw [norm_div, norm_one, Complex.norm_natCast, div_pow, one_pow]
      rw [hc]
      calc 1 / (n : ℝ) ^ 2 * nrm ((∑ j, (X j + R j)) *ᵥ v) ^ 2
          ≤ 1 / (n : ℝ) ^ 2 * (4 * n * (S + nrm v ^ 2)) :=
            mul_le_mul_of_nonneg_left hbound (by positivity)
        _ = 4 / n * (S + nrm v ^ 2) := by field_simp
    have hS0 : 0 ≤ S + nrm v ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) (sq_nonneg _)
    have h49 : 4 / (n : ℝ) * (S + nrm v ^ 2) ≤ 9 / n * (S + nrm v ^ 2) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hn'.le) hS0
    exact_mod_cast sub_nonneg.mpr (hXv.trans h49)

namespace L34Aux

open ChiAux L35Aux

lemma trace_mul_psd {κ : Type} [Fintype κ] [DecidableEq κ] {M τ : Matrix κ κ ℂ}
    (hM : M.PosSemidef) (hτ : τ.PosSemidef) : 0 ≤ (M * τ).trace.re := by
  obtain ⟨V, hV, t, ht⟩ : ∃ V : Matrix κ κ ℂ, V ∈ unitaryGroup κ ℂ ∧ ∃ t : κ → ℝ,
      τ = cd V (fun k => (t k : ℂ)) := by
    refine ⟨hτ.1.eigenvectorUnitary, hτ.1.eigenvectorUnitary.2, hτ.1.eigenvalues, ?_⟩
    have := hτ.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have ht0 : ∀ k, 0 ≤ t k := by
    intro k
    have h1 := hτ.dotProduct_mulVec_nonneg (V *ᵥ Pi.single k 1)
    rw [ht, cd_quad_col hV] at h1
    exact_mod_cast h1
  have hK : (Vᴴ * M * V).PosSemidef := by
    have := hM.conjTranspose_mul_mul_same V
    simpa using this
  rw [ht]
  unfold cd
  have : Matrix.trace (M * (V * diagonal (fun k => (t k : ℂ)) * Vᴴ)) =
      Matrix.trace ((Vᴴ * M * V) * diagonal (fun k => (t k : ℂ))) := by
    rw [show M * (V * diagonal (fun k => (t k : ℂ)) * Vᴴ) =
        (M * V * diagonal (fun k => (t k : ℂ))) * Vᴴ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [this]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  have h0 := (Complex.nonneg_iff.mp (hK.diag_nonneg (i := k)))
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonneg h0.1 (ht0 k)

end L34Aux

open OnlineShadow.LogRate L35Aux L34Aux ChiAux in
theorem L34Aux.lemma34 {d r : ℕ} (ψ : Fin d × Fin r → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (n : ℕ)
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : ShadowTomography.UpperBound.IsEffect A)
    (ξ : ℝ) (hξ : 0 < ξ) (hnξ : 18 ≤ (n : ℝ) * ξ ^ 2)
    (τ : Matrix (Fin n → Fin d × Fin r) (Fin n → Fin d × Fin r) ℂ) (hτ : τ.PosSemidef) :
    (spectralInd ψ n A ξ * τ).trace.re ≤ 9 / ξ ^ 2 * energy ψ n τ + 1 / 2 * τ.trace.re ∧
      (spectralInd ψ n A ξ * τ * spectralInd ψ n A ξ = τ →
        τ.trace.re ≤ 18 / ξ ^ 2 * energy ψ n τ) := by
  have hn1 : 1 ≤ n := by
    by_contra h
    push Not at h
    have : n = 0 := by omega
    subst this
    simp at hnξ
    linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  have hξ2 : 0 < ξ ^ 2 := by positivity
  -- Hermitian `X̄`
  have hXh : (Xbar ψ n A).IsHermitian := by
    rw [Matrix.IsHermitian, Xbar_eq ψ A hn1, conjTranspose_smul, conjTranspose_sum]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [copyOp_conjTranspose, (Bm_herm A hA ψ).eq]
  obtain ⟨W, hW, x, hx⟩ : ∃ W : Matrix (Fin n → Fin d × Fin r) (Fin n → Fin d × Fin r) ℂ,
      W ∈ unitaryGroup _ ℂ ∧ ∃ x : (Fin n → Fin d × Fin r) → ℝ,
      Xbar ψ n A = cd W (fun k => (x k : ℂ)) := by
    refine ⟨hXh.eigenvectorUnitary, hXh.eigenvectorUnitary.2, hXh.eigenvalues, ?_⟩
    have := hXh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  set ind : ℝ → ℝ := fun t => if ξ ≤ |t| then (1 : ℝ) else 0 with hind
  have hB : spectralInd ψ n A ξ = cd W (fun k => ((ind (x k) : ℝ) : ℂ)) := by
    unfold spectralInd
    rw [hx, cfc_cd hW]
  -- `B ⪯ X̄² / ξ²`
  have hBX : ((1 / ξ ^ 2 : ℝ) : ℂ) • (Xbar ψ n A * Xbar ψ n A) - spectralInd ψ n A ξ =
      cd W (fun k => ((x k ^ 2 / ξ ^ 2 - ind (x k) : ℝ) : ℂ)) := by
    rw [hB, hx, cd_mul hW, cd_smul, cd_sub]
    congr 1
    funext k
    push_cast
    ring
  have hBXpsd : (((1 / ξ ^ 2 : ℝ) : ℂ) • (Xbar ψ n A * Xbar ψ n A) -
      spectralInd ψ n A ξ).PosSemidef := by
    rw [hBX, ← Matrix.nonneg_iff_posSemidef]
    refine cd_nonneg W _ fun k => ?_
    simp only [hind]
    split_ifs with h
    · have : ξ ^ 2 ≤ x k ^ 2 := by
        have := sq_le_sq' (by linarith [abs_nonneg (x k), neg_abs_le (x k), le_abs_self (x k)])
          h
        nlinarith [sq_abs (x k), abs_nonneg (x k)]
      rw [sub_nonneg, le_div_iff₀ hξ2]
      linarith
    · rw [sub_zero]; positivity
  have h1 := trace_mul_psd hBXpsd hτ
  have h35 := trace_mul_psd (lemma35 ψ hψ n hn1 A hA) hτ
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, Complex.re_ofReal_mul] at h1 h35
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.trace_add, Complex.add_re] at h35
  have hE : energy ψ n τ = 1 / n * (numberOp ψ n * τ).trace.re := rfl
  have htr0 : 0 ≤ τ.trace.re := by
    have := trace_mul_psd Matrix.PosSemidef.one hτ
    simpa using this
  have hpart1 : (spectralInd ψ n A ξ * τ).trace.re ≤
      9 / ξ ^ 2 * energy ψ n τ + 1 / 2 * τ.trace.re := by
    rw [hE]
    have hc : 9 / (n * ξ ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have key : (spectralInd ψ n A ξ * τ).trace.re ≤
        1 / ξ ^ 2 * (9 / n * ((numberOp ψ n * τ).trace.re + τ.trace.re)) := by
      have := mul_le_mul_of_nonneg_left h35 (le_of_lt (one_div_pos.mpr hξ2))
      nlinarith
    calc (spectralInd ψ n A ξ * τ).trace.re
        ≤ 1 / ξ ^ 2 * (9 / n * ((numberOp ψ n * τ).trace.re + τ.trace.re)) := key
      _ = 9 / ξ ^ 2 * (1 / n * (numberOp ψ n * τ).trace.re) +
            9 / (n * ξ ^ 2) * τ.trace.re := by field_simp
      _ ≤ 9 / ξ ^ 2 * (1 / n * (numberOp ψ n * τ).trace.re) + 1 / 2 * τ.trace.re := by
          gcongr
  refine ⟨hpart1, fun hBτ => ?_⟩
  have hBB : spectralInd ψ n A ξ * spectralInd ψ n A ξ = spectralInd ψ n A ξ := by
    rw [hB, cd_mul hW]
    congr 1
    funext k
    simp only [hind]
    split_ifs <;> simp
  have htrB : τ.trace = (spectralInd ψ n A ξ * τ).trace := by
    conv_lhs => rw [← hBτ]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hBB]
  have := hpart1
  rw [← htrB] at this
  have hE' : 9 / ξ ^ 2 * energy ψ n τ + 1 / 2 * τ.trace.re =
      1 / 2 * (18 / ξ ^ 2 * energy ψ n τ) + 1 / 2 * τ.trace.re := by ring
  linarith

namespace L45Aux

open OnlineShadow.LogRate OptimalSpectrum.Entangled ChiAux L35Aux L34Aux

lemma liftObs_herm {d r : ℕ} (n : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : ShadowTomography.UpperBound.IsEffect A) :
    (liftObs n (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ))).IsHermitian := by
  unfold liftObs
  rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [copyOp_conjTranspose, (Aop_herm (r := r) A hA).eq]

lemma generic {d r : ℕ} (ψ : Fin d × Fin r → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (n : ℕ)
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : ShadowTomography.UpperBound.IsEffect A)
    (ξ : ℝ) (hξ : 0 < ξ) (hnξ : 18 ≤ (n : ℝ) * ξ ^ 2) (h : ℝ → ℝ) (h0 : ∀ x, 0 ≤ h x)
    (c : ℝ) (hc0 : 0 ≤ c) (hc : ∀ x, |x - mu A ψ| < ξ → h x ≤ c)
    (σ : Matrix (Fin n → Fin d × Fin r) (Fin n → Fin d × Fin r) ℂ) (hσ : σ.PosSemidef) :
    (cfc Real.sqrt (cfc h (liftObs n (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)))) * σ *
        cfc Real.sqrt (cfc h (liftObs n (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ))))).trace.re ≤
      2 * c * σ.trace.re + 18 / ξ ^ 2 * energy ψ n
        (cfc Real.sqrt (cfc h (liftObs n (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)))) * σ *
          cfc Real.sqrt (cfc h (liftObs n (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ))))) := by
  have hL := liftObs_herm (r := r) n A hA
  obtain ⟨W, hW, a, ha⟩ : ∃ W : Matrix (Fin n → Fin d × Fin r) (Fin n → Fin d × Fin r) ℂ,
      W ∈ unitaryGroup _ ℂ ∧ ∃ a : (Fin n → Fin d × Fin r) → ℝ,
      liftObs n (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) = cd W (fun k => (a k : ℂ)) := by
    refine ⟨hL.eigenvectorUnitary, hL.eigenvectorUnitary.2, hL.eigenvalues, ?_⟩
    have := hL.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  set μ := mu A ψ with hμ
  set S := cfc Real.sqrt (cfc h (liftObs n (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)))) with hSdef
  have hS : S = cd W (fun k => ((Real.sqrt (h (a k)) : ℝ) : ℂ)) := by
    rw [hSdef, ha, cfc_cd hW, cfc_cd hW]
  set ind : ℝ → ℝ := fun t => if ξ ≤ |t| then (1 : ℝ) else 0 with hind
  have hXbar : Xbar ψ n A = cd W (fun k => ((a k - μ : ℝ) : ℂ)) := by
    unfold Xbar
    rw [ha, ← cd_const hW, cd_sub]
    congr 1
    funext k
    push_cast
    rfl
  have hB : spectralInd ψ n A ξ = cd W (fun k => ((ind (a k - μ) : ℝ) : ℂ)) := by
    unfold spectralInd
    rw [hXbar, cfc_cd hW]
  set τ := S * σ * S with hτdef
  have hSh : Sᴴ = S := by rw [hS]; exact (cd_isHermitian W _).eq
  have hτ : τ.PosSemidef := by
    have := hσ.mul_mul_conjTranspose_same S
    rw [hSh] at this
    exact this
  have h34 := (lemma34 ψ hψ n A hA ξ hξ hnξ τ hτ).1
  -- the complementary part
  have hG : S * (1 - spectralInd ψ n A ξ) * S =
      cd W (fun k => ((h (a k) * (1 - ind (a k - μ)) : ℝ) : ℂ)) := by
    rw [hS, hB, ← cd_one W hW, cd_sub, cd_mul hW, cd_mul hW]
    congr 1
    funext k
    have := Real.mul_self_sqrt (h0 (a k))
    push_cast
    rw [show ((Real.sqrt (h (a k)) : ℂ)) * (1 - (ind (a k - μ) : ℂ)) * (Real.sqrt (h (a k)) : ℂ) =
      ((Real.sqrt (h (a k)) * Real.sqrt (h (a k)) : ℝ) : ℂ) * (1 - (ind (a k - μ) : ℂ)) by
        push_cast; ring, this]
  have hcG : ((c : ℂ) • 1 - S * (1 - spectralInd ψ n A ξ) * S).PosSemidef := by
    rw [hG, ← cd_const hW, cd_sub, ← Matrix.nonneg_iff_posSemidef]
    have := cd_nonneg W (fun k => c - h (a k) * (1 - ind (a k - μ))) (fun k => by
      simp only [hind]
      split_ifs with hk
      · simp [hc0]
      · push Not at hk
        have := hc (a k) hk
        simp only [sub_zero, mul_one]
        linarith)
    convert this using 2
    funext k
    push_cast
    rfl
  have hcomp := trace_mul_psd hcG hσ
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at hcomp
  have hsplit : τ.trace = (spectralInd ψ n A ξ * τ).trace +
      ((1 - spectralInd ψ n A ξ) * τ).trace := by
    rw [← Matrix.trace_add, ← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]
  have hcyc : ((1 - spectralInd ψ n A ξ) * τ).trace =
      (S * (1 - spectralInd ψ n A ξ) * S * σ).trace := by
    rw [hτdef, show (1 - spectralInd ψ n A ξ) * (S * σ * S) =
        ((1 - spectralInd ψ n A ξ) * S * σ) * S by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hre := congrArg Complex.re hsplit
  rw [Complex.add_re, hcyc] at hre
  have e : 18 / ξ ^ 2 * energy ψ n τ = 2 * (9 / ξ ^ 2 * energy ψ n τ) := by ring
  rw [e]
  linarith

end L45Aux

namespace L45Aux

open OnlineShadow.LogRate

lemma log_nonneg' (b lam x : ℝ) : 0 ≤ logistic b lam x := by
  unfold logistic; positivity

lemma log_le_one (b lam x : ℝ) : logistic b lam x ≤ 1 := by
  unfold logistic
  rw [div_le_one (by positivity)]
  linarith [Real.exp_pos (lam * (b - x))]

lemma exp_ge_one_of (lam ε : ℝ) (hlam : lam ≤ 0) (hε : 0 < ε) : 1 ≤ Real.exp (-(lam * ε / 16)) := by
  apply Real.one_le_exp
  nlinarith

/-- Low side: if `b - x ≥ ε/16` then `f(x) ≤ e^{-λε/16}`. -/
lemma log_low (b lam x ε : ℝ) (hε : 0 < ε) (hx : ε / 16 ≤ b - x) :
    logistic b lam x ≤ Real.exp (-(lam * ε / 16)) := by
  by_cases hlam : lam ≤ 0
  · exact (log_le_one b lam x).trans (exp_ge_one_of lam ε hlam hε)
  · push Not at hlam
    unfold logistic
    have hy : lam * ε / 16 ≤ lam * (b - x) := by nlinarith
    calc 1 / (1 + Real.exp (lam * (b - x))) ≤ 1 / Real.exp (lam * (b - x)) := by
          apply one_div_le_one_div_of_le (Real.exp_pos _); linarith
      _ = Real.exp (-(lam * (b - x))) := by rw [Real.exp_neg, one_div]
      _ ≤ Real.exp (-(lam * ε / 16)) := Real.exp_le_exp.mpr (by linarith)

/-- High side: if `b - x ≤ -ε/16` then `1 - f(x) ≤ e^{-λε/16}`. -/
lemma log_high (b lam x ε : ℝ) (hε : 0 < ε) (hx : b - x ≤ -(ε / 16)) :
    1 - logistic b lam x ≤ Real.exp (-(lam * ε / 16)) := by
  by_cases hlam : lam ≤ 0
  · have := log_nonneg' b lam x
    have := exp_ge_one_of lam ε hlam hε
    linarith
  · push Not at hlam
    unfold logistic
    have hy : lam * (b - x) ≤ -(lam * ε / 16) := by nlinarith
    have he := Real.exp_pos (lam * (b - x))
    have h1 : 1 - 1 / (1 + Real.exp (lam * (b - x))) =
        Real.exp (lam * (b - x)) / (1 + Real.exp (lam * (b - x))) := by
      field_simp; ring
    rw [h1]
    calc Real.exp (lam * (b - x)) / (1 + Real.exp (lam * (b - x)))
        ≤ Real.exp (lam * (b - x)) := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
      _ ≤ Real.exp (-(lam * ε / 16)) := Real.exp_le_exp.mpr hy

end L45Aux

open OnlineShadow.LogRate OptimalSpectrum.Entangled ChiAux L35Aux L34Aux L45Aux in
theorem solution {d r : ℕ} (ψ : Fin d × Fin r → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (n : ℕ)
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : ShadowTomography.UpperBound.IsEffect A)
    (ε θ lam : ℝ) (hε : 0 < ε) (hnε : 4608 < (n : ℝ) * ε ^ 2)
    (σ : Matrix (Fin n → Fin d × Fin r) (Fin n → Fin d × Fin r) ℂ) (hσ : σ.PosSemidef) :
    let F := cfc (logistic (θ - ε / 8) lam) (liftObs n (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)))
    (IsLowTest (marginal ψ) A θ ε →
      (cfc Real.sqrt F * σ * cfc Real.sqrt F).trace.re ≤
        2 * Real.exp (-(lam * ε / 16)) * σ.trace.re +
          4608 / ε ^ 2 * energy ψ n (cfc Real.sqrt F * σ * cfc Real.sqrt F)) ∧
    (IsHighTest (marginal ψ) A θ →
      (cfc Real.sqrt (1 - F) * σ * cfc Real.sqrt (1 - F)).trace.re ≤
        2 * Real.exp (-(lam * ε / 16)) * σ.trace.re +
          4608 / ε ^ 2 * energy ψ n (cfc Real.sqrt (1 - F) * σ * cfc Real.sqrt (1 - F))) := by
  intro F
  set ξ := ε / 16 with hξdef
  have hξ : 0 < ξ := by positivity
  have hnξ : 18 ≤ (n : ℝ) * ξ ^ 2 := by
    rw [hξdef]
    nlinarith
  have h4608 : 4608 / ε ^ 2 = 18 / ξ ^ 2 := by
    rw [hξdef]
    field_simp
    ring
  have hexp0 : 0 ≤ Real.exp (-(lam * ε / 16)) := (Real.exp_pos _).le
  constructor
  · intro hlow
    have hlow' : mu A ψ ≤ θ - ε / 4 := hlow
    have hc : ∀ x, |x - mu A ψ| < ξ →
        logistic (θ - ε / 8) lam x ≤ Real.exp (-(lam * ε / 16)) := by
      intro x hx
      apply log_low _ _ _ _ hε
      have := (abs_lt.mp hx).2
      rw [hξdef] at this
      linarith
    have := generic ψ hψ n A hA ξ hξ hnξ (logistic (θ - ε / 8) lam) (log_nonneg' _ _)
      _ hexp0 hc σ hσ
    rw [h4608]
    exact this
  · intro hhigh
    have hhigh' : θ < mu A ψ := hhigh
    have hL := liftObs_herm (r := r) n A hA
    obtain ⟨W, hW, a, ha⟩ : ∃ W : Matrix (Fin n → Fin d × Fin r) (Fin n → Fin d × Fin r) ℂ,
        W ∈ unitaryGroup _ ℂ ∧ ∃ a : (Fin n → Fin d × Fin r) → ℝ,
        liftObs n (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) = cd W (fun k => (a k : ℂ)) := by
      refine ⟨hL.eigenvectorUnitary, hL.eigenvectorUnitary.2, hL.eigenvalues, ?_⟩
      have := hL.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at this
      exact this
    have h1F : 1 - F = cfc (fun x => 1 - logistic (θ - ε / 8) lam x)
        (liftObs n (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ))) := by
      simp only [F]
      rw [ha, cfc_cd hW, cfc_cd hW, ← cd_one W hW, cd_sub]
      congr 1
      funext k
      push_cast
      rfl
    rw [h1F]
    have hc : ∀ x, |x - mu A ψ| < ξ →
        1 - logistic (θ - ε / 8) lam x ≤ Real.exp (-(lam * ε / 16)) := by
      intro x hx
      apply log_high _ _ _ _ hε
      have := (abs_lt.mp hx).1
      rw [hξdef] at this
      linarith
    have := generic ψ hψ n A hA ξ hξ hnξ (fun x => 1 - logistic (θ - ε / 8) lam x)
      (fun x => sub_nonneg.mpr (log_le_one _ _ _)) _ hexp0 hc σ hσ
    rw [h4608]
    exact this
