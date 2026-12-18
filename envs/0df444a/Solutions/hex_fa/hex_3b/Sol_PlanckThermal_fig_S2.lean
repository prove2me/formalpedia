-- Prove2me | solution 1 for PlanckThermal.fig_S2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:38:25.227834+00:00
-- url     : https://prove2.me/submissions/615d2cd9-eb40-46f1-9f3e-a572e635255b

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Definitions.hex_da.hex_09.Def_PlanckThermal_ChiTilde
import Theorems.hex_51.hex_34.Thm_PlanckThermal_seminorm_props

open Matrix
open scoped ComplexOrder MatrixOrder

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

/-- The SLD metric of a direction commuting with a full-rank state. -/
lemma sld_commuting {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p c : d → ℝ)
    (hp : ∀ i, 0 < p i) :
    sldMetric (cd U (fun i => (p i : ℂ))) (cd U (fun i => ((p i * c i : ℝ) : ℂ))) =
      ∑ i, p i * c i ^ 2 := by
  have hH : (cd U (fun i => (p i : ℂ))).IsHermitian := cd_isHermitian U p
  have hPD := cd_posDef hU p hp
  unfold sldMetric
  rw [dif_pos hH]
  have hW : (hH.eigenvectorUnitary : Matrix d d ℂ) ∈ unitaryGroup d ℂ := hH.eigenvectorUnitary.2
  have hspec : cd U (fun i => (p i : ℂ)) = (hH.eigenvectorUnitary : Matrix d d ℂ) *
      diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) *
        (hH.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hlam : ∀ i, 0 < hH.eigenvalues i := fun i => hPD.eigenvalues_pos i
  obtain ⟨W, hWdef⟩ : ∃ W, W = (hH.eigenvectorUnitary : Matrix d d ℂ) := ⟨_, rfl⟩
  obtain ⟨lam, hlamdef⟩ : ∃ lam, lam = hH.eigenvalues := ⟨_, rfl⟩
  rw [← hWdef, ← hlamdef]
  rw [← hWdef, ← hlamdef] at hspec
  rw [← hWdef] at hW
  rw [← hlamdef] at hlam
  have hWW : Wᴴ * W = 1 := conj_mul_unitary hW
  have hWW' : W * Wᴴ = 1 := unitary_mul_conj hW
  set Γ := Wᴴ * cd U (fun i => ((c i : ℝ) : ℂ)) * W with hΓ
  have hΛ : Wᴴ * cd U (fun i => (p i : ℂ)) * W = diagonal (fun i => ((lam i : ℝ) : ℂ)) := by
    rw [hspec]
    calc Wᴴ * (W * diagonal (fun i => ((lam i : ℝ) : ℂ)) * Wᴴ) * W
        = (Wᴴ * W) * diagonal (fun i => ((lam i : ℝ) : ℂ)) * (Wᴴ * W) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWW, Matrix.one_mul, Matrix.mul_one]
  have hA1 : cd U (fun i => ((p i * c i : ℝ) : ℂ)) =
      cd U (fun i => (p i : ℂ)) * cd U (fun i => ((c i : ℝ) : ℂ)) := by
    rw [cd_mul hU]; congr 1; ext i; push_cast; ring
  have hA2 : cd U (fun i => ((p i * c i : ℝ) : ℂ)) =
      cd U (fun i => ((c i : ℝ) : ℂ)) * cd U (fun i => (p i : ℂ)) := by
    rw [cd_mul hU]; congr 1; ext i; push_cast; ring
  have hB1 : Wᴴ * cd U (fun i => ((p i * c i : ℝ) : ℂ)) * W =
      diagonal (fun i => ((lam i : ℝ) : ℂ)) * Γ := by
    rw [hA1, ← hΛ, hΓ]
    calc Wᴴ * (cd U (fun i => (p i : ℂ)) * cd U (fun i => ((c i : ℝ) : ℂ))) * W
        = Wᴴ * cd U (fun i => (p i : ℂ)) * (W * Wᴴ) * cd U (fun i => ((c i : ℝ) : ℂ)) * W := by
          rw [hWW']; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hB2 : Wᴴ * cd U (fun i => ((p i * c i : ℝ) : ℂ)) * W =
      Γ * diagonal (fun i => ((lam i : ℝ) : ℂ)) := by
    rw [hA2, ← hΛ, hΓ]
    calc Wᴴ * (cd U (fun i => ((c i : ℝ) : ℂ)) * cd U (fun i => (p i : ℂ))) * W
        = Wᴴ * cd U (fun i => ((c i : ℝ) : ℂ)) * (W * Wᴴ) * cd U (fun i => (p i : ℂ)) * W := by
          rw [hWW']; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  -- termwise identity
  have hterm : ∀ i j, (if lam i + lam j = 0 then (0 : ℝ) else
      2 * ‖(Wᴴ * cd U (fun i => ((p i * c i : ℝ) : ℂ)) * W) i j‖ ^ 2 / (lam i + lam j)) =
      lam i * ‖Γ i j‖ ^ 2 := by
    intro i j
    have hne : lam i + lam j ≠ 0 := (add_pos (hlam i) (hlam j)).ne'
    rw [if_neg hne]
    have e1 : (Wᴴ * cd U (fun i => ((p i * c i : ℝ) : ℂ)) * W) i j = (lam i : ℂ) * Γ i j := by
      rw [hB1, Matrix.diagonal_mul]
    have e2 : (Wᴴ * cd U (fun i => ((p i * c i : ℝ) : ℂ)) * W) i j = Γ i j * (lam j : ℂ) := by
      rw [hB2, Matrix.mul_diagonal]
    by_cases hg : Γ i j = 0
    · rw [e1, hg]; simp
    · have hij : lam i = lam j := by
        have := e1.symm.trans e2
        have h2 : ((lam i : ℂ) - (lam j : ℂ)) * Γ i j = 0 := by linear_combination this
        rcases mul_eq_zero.mp h2 with h3 | h3
        · exact_mod_cast sub_eq_zero.mp h3
        · exact absurd h3 hg
      rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hlam i), ← hij]
      have := hlam i
      field_simp
      ring
  simp only [hterm]
  -- Σ_i Σ_j λ_i ‖Γ_ij‖² = Re Tr(Λ Γ Γᴴ) = Σ p c²
  have htrace : (Matrix.trace (diagonal (fun i => ((lam i : ℝ) : ℂ)) * Γ * Γᴴ)).re =
      ∑ i, ∑ j, lam i * ‖Γ i j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, Complex.re_ofReal_mul, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  rw [← htrace]
  have hprod : diagonal (fun i => ((lam i : ℝ) : ℂ)) * Γ * Γᴴ =
      Wᴴ * (cd U (fun i => ((p i * c i * c i : ℝ) : ℂ))) * W := by
    rw [← hΛ, hΓ, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      cd_conjTranspose]
    have hc : (fun i => star ((c i : ℝ) : ℂ)) = fun i => ((c i : ℝ) : ℂ) := by ext i; simp
    rw [hc]
    have : cd U (fun i => ((p i * c i * c i : ℝ) : ℂ)) =
        cd U (fun i => (p i : ℂ)) * cd U (fun i => ((c i : ℝ) : ℂ)) *
          cd U (fun i => ((c i : ℝ) : ℂ)) := by
      rw [cd_mul hU, cd_mul hU]; congr 1; ext i; push_cast; ring
    rw [this]
    calc Wᴴ * cd U (fun i => (p i : ℂ)) * W * (Wᴴ * cd U (fun i => ((c i : ℝ) : ℂ)) * W) *
          (Wᴴ * (cd U (fun i => ((c i : ℝ) : ℂ)) * W))
        = Wᴴ * cd U (fun i => (p i : ℂ)) * (W * Wᴴ) * cd U (fun i => ((c i : ℝ) : ℂ)) *
            (W * Wᴴ) * cd U (fun i => ((c i : ℝ) : ℂ)) * W := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWW']; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hprod, Matrix.trace_mul_cycle, hWW', Matrix.one_mul, cd_trace hU, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_re]
  ring

lemma matDeriv_cd (U : Matrix d d ℂ) (q : d → ℝ → ℝ) (q' : d → ℝ)
    (h : ∀ k, HasDerivAt (q k) (q' k) 0) :
    matDeriv (fun θ => cd U (fun k => ((q k θ : ℝ) : ℂ))) 0 = cd U (fun k => ((q' k : ℝ) : ℂ)) := by
  ext i j
  unfold matDeriv
  rw [Matrix.of_apply]
  simp only [cd_apply]
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro k _
  exact (((h k).ofReal_comp).const_mul (U i k)).mul_const (star (U j k))

lemma qfi_ind {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) (I : Finset d) :
    qfi (expFam (-(cfc Real.log (cd U (fun i => (p i : ℂ)))))
      (cd U (fun i => ((if i ∈ I then 1 else 0 : ℝ) : ℂ)))) 0 =
      (∑ i ∈ I, p i) * (1 - ∑ i ∈ I, p i) := by
  rw [cfc_cd hU p Real.log, cd_neg]
  obtain ⟨ind, hind⟩ : ∃ ind : d → ℝ, ind = fun i => if i ∈ I then 1 else 0 := ⟨_, rfl⟩
  rw [show (fun i => ((if i ∈ I then 1 else 0 : ℝ) : ℂ)) = fun i => ((ind i : ℝ) : ℂ) by
    rw [hind]]
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → ℝ, Z = fun θ => ∑ j, p j * Real.exp (-θ * ind j) := ⟨_, rfl⟩
  have hZpos : ∀ θ, 0 < Z θ := by
    intro θ
    rw [hZ]
    have hne : (Finset.univ : Finset d).Nonempty := by
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty] at hcon
      rw [hcon, Finset.sum_empty] at hsum
      exact zero_ne_one hsum
    exact Finset.sum_pos (fun j _ => mul_pos (hp j) (Real.exp_pos _)) hne
  have hfam : ∀ θ : ℝ, expFam (cd U (fun i => -((Real.log (p i) : ℝ) : ℂ)))
      (cd U (fun i => ((ind i : ℝ) : ℂ))) θ =
      cd U (fun i => ((p i * Real.exp (-θ * ind i) / Z θ : ℝ) : ℂ)) := by
    intro θ
    unfold expFam
    have h1 : cd U (fun i => -((Real.log (p i) : ℝ) : ℂ)) + (θ : ℂ) • cd U (fun i => ((ind i : ℝ) : ℂ)) =
        cd U (fun i => ((-Real.log (p i) + θ * ind i : ℝ) : ℂ)) := by
      rw [cd_smul, cd_add]
      congr 1
      ext i
      push_cast
      ring
    rw [h1, gibbs_cd hU]
    have h2 : ∀ i, Real.exp (-1 * (-Real.log (p i) + θ * ind i)) = p i * Real.exp (-θ * ind i) := by
      intro i
      rw [show -1 * (-Real.log (p i) + θ * ind i) = Real.log (p i) + -θ * ind i by ring,
        Real.exp_add, Real.exp_log (hp i)]
    simp only [h2, hZ]
  unfold qfi
  rw [show expFam (cd U (fun i => -((Real.log (p i) : ℝ) : ℂ))) (cd U (fun i => ((ind i : ℝ) : ℂ))) =
    fun θ => cd U (fun i => ((p i * Real.exp (-θ * ind i) / Z θ : ℝ) : ℂ)) from funext hfam]
  have hZ0 : Z 0 = 1 := by
    rw [hZ]; simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]; exact hsum
  -- derivative
  have hderZ : HasDerivAt Z (∑ j, p j * (Real.exp (-0 * ind j) * (-1 * ind j))) 0 := by
    rw [hZ]
    apply HasDerivAt.fun_sum
    intro j _
    exact ((((hasDerivAt_id (0 : ℝ)).neg).mul_const (ind j)).exp).const_mul (p j)
  have hderq : ∀ k, HasDerivAt (fun θ => p k * Real.exp (-θ * ind k) / Z θ)
      (p k * (∑ j ∈ I, p j - ind k)) 0 := by
    intro k
    have hnum : HasDerivAt (fun θ => p k * Real.exp (-θ * ind k))
        (p k * (Real.exp (-0 * ind k) * (-1 * ind k))) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).neg).mul_const (ind k)).exp).const_mul (p k)
    refine (hnum.div hderZ (hZpos 0).ne').congr_deriv ?_
    rw [hZ0]
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, one_pow, div_one, one_mul]
    have hP : ∑ j, p j * (-1 * ind j) = -(∑ j ∈ I, p j) := by
      have h3 : ∀ j, p j * (-1 * ind j) = -(if j ∈ I then p j else 0) := by
        intro j; rw [hind]; dsimp only; split_ifs <;> ring
      simp only [h3, Finset.sum_neg_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hP]
    ring
  rw [matDeriv_cd U _ _ hderq]
  beta_reduce
  have hq0 : (fun i => ((p i * Real.exp (-(0 : ℝ) * ind i) / Z 0 : ℝ) : ℂ)) = fun i => (p i : ℂ) := by
    ext i
    rw [hZ0]
    simp
  rw [hq0]
  rw [show (fun k => ((p k * (∑ j ∈ I, p j - ind k) : ℝ) : ℂ)) =
    fun k => ((p k * (∑ j ∈ I, p j - ind k) : ℝ) : ℂ) from rfl]
  rw [sld_commuting hU p (fun k => ∑ j ∈ I, p j - ind k) hp]
  -- Σ p_k (P - ind_k)² = P (1 - P)
  have hind2 : ∀ k, ind k ^ 2 = ind k := by
    intro k; rw [hind]; dsimp only; split_ifs <;> norm_num
  have hsumind : ∑ k, p k * ind k = ∑ j ∈ I, p j := by
    rw [hind]
    simp only [mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_mem]
  have : ∀ k, p k * (∑ j ∈ I, p j - ind k) ^ 2 =
      (∑ j ∈ I, p j) ^ 2 * p k - 2 * (∑ j ∈ I, p j) * (p k * ind k) + p k * ind k := by
    intro k
    have h := hind2 k
    calc p k * (∑ j ∈ I, p j - ind k) ^ 2
        = (∑ j ∈ I, p j) ^ 2 * p k - 2 * (∑ j ∈ I, p j) * (p k * ind k) + p k * ind k ^ 2 := by
          ring
      _ = _ := by rw [h]
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
    hsumind]
  ring

section DerivBound

noncomputable local instance instNRmat : NormedRing (Matrix d d ℂ) := Matrix.linftyOpNormedRing
noncomputable local instance instNAmat : NormedAlgebra ℂ (Matrix d d ℂ) :=
  Matrix.linftyOpNormedAlgebra

lemma entry_le_norm (M : Matrix d d ℂ) (i j : d) : ‖M i j‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖M i j‖₊ ≤ ∑ k, ‖M i k‖₊ :=
    Finset.single_le_sum (f := fun k => ‖M i k‖₊) (fun k _ => zero_le) (Finset.mem_univ j)
  have h2 : ∑ k, ‖M i k‖₊ ≤ (Finset.univ : Finset d).sup fun i => ∑ k, ‖M i k‖₊ :=
    Finset.le_sup (f := fun i => ∑ k, ‖M i k‖₊) (Finset.mem_univ i)
  have h3 := h1.trans h2
  exact_mod_cast h3

lemma norm_le_of_entries (M : Matrix d d ℂ) (K : ℝ) (hK : 0 ≤ K) (h : ∀ i j, ‖M i j‖ ≤ K) :
    ‖M‖ ≤ Fintype.card d * K := by
  rw [Matrix.linfty_opNorm_def]
  have hB : 0 ≤ (Fintype.card d : ℝ) * K := by positivity
  have hsup : ((Finset.univ : Finset d).sup fun i => ∑ k, ‖M i k‖₊) ≤
      ((Fintype.card d : ℝ) * K).toNNReal := by
    apply Finset.sup_le
    intro i _
    rw [Real.le_toNNReal_iff_coe_le hB, NNReal.coe_sum]
    calc ∑ k, (‖M i k‖₊ : ℝ) = ∑ k, ‖M i k‖ := rfl
      _ ≤ ∑ _k : d, K := Finset.sum_le_sum fun k _ => h i k
      _ = Fintype.card d * K := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc (((Finset.univ : Finset d).sup fun i => ∑ k, ‖M i k‖₊ : NNReal) : ℝ)
      ≤ (((Fintype.card d : ℝ) * K).toNNReal : ℝ) := NNReal.coe_le_coe.mpr hsup
    _ = _ := Real.coe_toNNReal _ hB

lemma deriv_bound {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) :
    ∃ K : ℝ, ∀ Y : Matrix d d ℂ, (∀ i j, ‖Y i j‖ ≤ (Fintype.card d : ℝ)) →
      ∀ i j, ‖(matDeriv (expFam (cd U (fun i => -((Real.log (p i) : ℝ) : ℂ))) Y) 0) i j‖ ≤ K := by
  obtain ⟨X, hX⟩ : ∃ X, X = cd U (fun i => -((Real.log (p i) : ℝ) : ℂ)) := ⟨_, rfl⟩
  rw [← hX]
  have hE0 : NormedSpace.exp (-X) = cd U (fun i => (p i : ℂ)) := by
    rw [hX, cd_neg, cd_exp hU]
    congr 1
    ext i
    rw [neg_neg, ← Complex.ofReal_exp, Real.exp_log (hp i)]
  have hT0 : Matrix.trace (NormedSpace.exp (-X)) = 1 := by
    rw [hE0, cd_trace hU]; exact_mod_cast hsum
  have hL0 := ((NormedSpace.exp_analytic (𝕂 := ℂ) (-X)).differentiableAt).hasFDerivAt
  have hL := hL0.restrictScalars ℝ
  let ent : d → d → (Matrix d d ℂ →L[ℝ] ℂ) := fun i j =>
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  let tr : Matrix d d ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap d ℝ ℂ)
  set c : ℝ := (Fintype.card d : ℝ) with hc
  obtain ⟨G, hG⟩ : ∃ G : d → d → Matrix d d ℂ,
      G = fun k l => fderiv ℂ NormedSpace.exp (-X) (Matrix.single k l 1) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ i, ∑ j, ∑ k, ∑ l, ‖G k l i j‖ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ∑ i, ∑ j, ‖cd U (fun i => (p i : ℂ)) i j‖ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => norm_nonneg _
  have hR0 : 0 ≤ R := by
    rw [hR]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  refine ⟨c * (c * M) * R + c * M, ?_⟩
  intro Y hY i j
  -- derivative of the exponent path
  have hγ : HasDerivAt (fun θ : ℝ => -(X + (θ : ℂ) • Y)) (-((1 : ℂ) • Y)) 0 :=
    ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).smul_const Y |>.const_add X).neg
  have hγ0 : -(X + ((0 : ℝ) : ℂ) • Y) = -X := by simp
  have hL' : HasFDerivAt NormedSpace.exp ((fderiv ℂ NormedSpace.exp (-X)).restrictScalars ℝ)
      (-(X + ((0 : ℝ) : ℂ) • Y)) := by
    rw [hγ0]; exact hL
  set E' := ((fderiv ℂ NormedSpace.exp (-X)).restrictScalars ℝ) (-((1 : ℂ) • Y)) with hE'
  have hE : HasDerivAt (fun θ : ℝ => NormedSpace.exp (-(X + (θ : ℂ) • Y))) E' 0 :=
    hL'.comp_hasDerivAt (0 : ℝ) hγ
  have hT : HasDerivAt (fun θ : ℝ => Matrix.trace (NormedSpace.exp (-(X + (θ : ℂ) • Y))))
      (Matrix.trace E') 0 :=
    (tr.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hE)
  have hEij : HasDerivAt (fun θ : ℝ => NormedSpace.exp (-(X + (θ : ℂ) • Y)) i j) (E' i j) 0 :=
    ((ent i j).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hE)
  have hT0' : Matrix.trace (NormedSpace.exp (-(X + ((0 : ℝ) : ℂ) • Y))) ≠ 0 := by
    rw [hγ0, hT0]; exact one_ne_zero
  have hg := (hT.fun_inv hT0').mul hEij
  have hfun : (fun θ : ℝ => expFam X Y θ i j) = fun θ : ℝ =>
      (Matrix.trace (NormedSpace.exp (-(X + (θ : ℂ) • Y))))⁻¹ *
        NormedSpace.exp (-(X + (θ : ℂ) • Y)) i j := by
    funext θ
    simp [expFam, gibbs, Matrix.smul_apply]
  have hderiv : (matDeriv (expFam X Y) 0) i j =
      -Matrix.trace E' / Matrix.trace (NormedSpace.exp (-(X + ((0 : ℝ) : ℂ) • Y))) ^ 2 *
          NormedSpace.exp (-(X + ((0 : ℝ) : ℂ) • Y)) i j +
        (Matrix.trace (NormedSpace.exp (-(X + ((0 : ℝ) : ℂ) • Y))))⁻¹ * E' i j := by
    unfold matDeriv
    rw [Matrix.of_apply, hfun]
    exact hg.deriv
  rw [hderiv, hγ0, hT0, hE0]
  simp only [one_pow, div_one, inv_one, one_mul]
  -- expand E' in the matrix-unit basis
  have hYsum : -((1 : ℂ) • Y) = ∑ k, ∑ l, (-Y k l) • Matrix.single k l (1 : ℂ) := by
    rw [one_smul]
    conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
    ext a b
    simp only [Matrix.neg_apply, Matrix.single_apply]
    split_ifs <;> simp
  have hE'ij : ∀ a b, E' a b = ∑ k, ∑ l, (-Y k l) * G k l a b := by
    intro a b
    rw [hE', ContinuousLinearMap.coe_restrictScalars', hYsum, map_sum]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hG]
  have hE'b : ∀ a b, ‖E' a b‖ ≤ c * M := by
    intro a b
    rw [hE'ij]
    calc ‖∑ k, ∑ l, (-Y k l) * G k l a b‖ ≤ ∑ k, ∑ l, ‖(-Y k l) * G k l a b‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => norm_sum_le _ _)
      _ ≤ ∑ k, ∑ l, c * ‖G k l a b‖ := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
          rw [norm_mul, norm_neg]
          exact mul_le_mul_of_nonneg_right (hY k l) (norm_nonneg _)
      _ = c * ∑ k, ∑ l, ‖G k l a b‖ := by simp only [Finset.mul_sum]
      _ ≤ c * M := by
          apply mul_le_mul_of_nonneg_left _ hc0
          have h1 : ∑ k, ∑ l, ‖G k l a b‖ ≤ ∑ j, ∑ k, ∑ l, ‖G k l a j‖ :=
            Finset.single_le_sum (f := fun j => ∑ k, ∑ l, ‖G k l a j‖)
              (fun j _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => norm_nonneg _)
              (Finset.mem_univ b)
          have h2 : ∑ j, ∑ k, ∑ l, ‖G k l a j‖ ≤ M := by
            rw [hM]
            exact Finset.single_le_sum (f := fun i => ∑ j, ∑ k, ∑ l, ‖G k l i j‖)
              (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
                Finset.sum_nonneg fun l _ => norm_nonneg _) (Finset.mem_univ a)
          exact h1.trans h2
  have hTn : ‖Matrix.trace E'‖ ≤ c * (c * M) := by
    unfold Matrix.trace
    calc ‖∑ k, Matrix.diag E' k‖ ≤ ∑ k, ‖Matrix.diag E' k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : d, c * M := Finset.sum_le_sum fun k _ => hE'b k k
      _ = c * (c * M) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hρij : ‖cd U (fun i => (p i : ℂ)) i j‖ ≤ R := by
    have h1 : ‖cd U (fun i => (p i : ℂ)) i j‖ ≤ ∑ b, ‖cd U (fun i => (p i : ℂ)) i b‖ :=
      Finset.single_le_sum (f := fun b => ‖cd U (fun i => (p i : ℂ)) i b‖)
        (fun b _ => norm_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ b, ‖cd U (fun i => (p i : ℂ)) i b‖ ≤ R := by
      rw [hR]
      exact Finset.single_le_sum (f := fun a => ∑ b, ‖cd U (fun i => (p i : ℂ)) a b‖)
        (fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg _) (Finset.mem_univ i)
    exact h1.trans h2
  calc ‖-Matrix.trace E' * cd U (fun i => (p i : ℂ)) i j + E' i j‖
      ≤ ‖Matrix.trace E'‖ * ‖cd U (fun i => (p i : ℂ)) i j‖ + ‖E' i j‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_neg]
    _ ≤ c * (c * M) * R + c * M := by
        have h2 : 0 ≤ ‖cd U (fun i => (p i : ℂ)) i j‖ := norm_nonneg _
        have := hE'b i j
        nlinarith [norm_nonneg (Matrix.trace E')]

end DerivBound

lemma unitary_entry_le {V : Matrix d d ℂ} (hV : V ∈ unitaryGroup d ℂ) (a b : d) : ‖V a b‖ ≤ 1 := by
  have h := congrFun (congrFun (conj_mul_unitary hV) b) b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  have h2 : ∑ x, ‖V x b‖ ^ 2 = 1 := by
    have := congrArg Complex.re h
    rw [Complex.re_sum] at this
    simp only [Complex.one_re] at this
    rw [← this]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have h3 : ‖V a b‖ ^ 2 ≤ 1 := by
    rw [← h2]
    exact Finset.single_le_sum (f := fun x => ‖V x b‖ ^ 2) (fun x _ => sq_nonneg _)
      (Finset.mem_univ a)
  nlinarith [norm_nonneg (V a b)]

lemma rayleigh_bounds (V : Matrix d d ℂ) (hV : V ∈ unitaryGroup d ℂ) (μ : d → ℝ) (k0 k1 : d)
    (h0 : ∀ k, μ k0 ≤ μ k) (h1 : ∀ k, μ k ≤ μ k1) :
    IsLeast (rayleighSet (cd V (fun i => (μ i : ℂ)))) (μ k0) ∧
      IsGreatest (rayleighSet (cd V (fun i => (μ i : ℂ)))) (μ k1) := by
  refine ⟨⟨rayleigh_col V hV μ k0, ?_⟩, ⟨rayleigh_col V hV μ k1, ?_⟩⟩
  · rintro r ⟨v, hv, rfl⟩
    rw [rayleigh_cd]
    calc μ k0 = ∑ i, μ k0 * ‖(Vᴴ *ᵥ v) i‖ ^ 2 := by rw [← Finset.mul_sum, unit_sum V hV v hv, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h0 i) (sq_nonneg _)
  · rintro r ⟨v, hv, rfl⟩
    rw [rayleigh_cd]
    calc ∑ i, μ i * ‖(Vᴴ *ᵥ v) i‖ ^ 2 ≤ ∑ i, μ k1 * ‖(Vᴴ *ᵥ v) i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h1 i) (sq_nonneg _)
      _ = μ k1 := by rw [← Finset.mul_sum, unit_sum V hV v hv, mul_one]

lemma reduce_dir (X : Matrix d d ℂ) (hX : X.IsHermitian) (X' : Matrix d d ℂ) (hX' : X'.IsHermitian)
    (hsn : specSeminorm X' = 1) :
    ∃ Y : Matrix d d ℂ, (∀ i j, ‖Y i j‖ ≤ (Fintype.card d : ℝ)) ∧ expFam X X' = expFam X Y := by
  have hspec0 : X' = (hX'.eigenvectorUnitary : Matrix d d ℂ) *
      diagonal (fun i => ((hX'.eigenvalues i : ℝ) : ℂ)) *
        (hX'.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
    have := hX'.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hV : (hX'.eigenvectorUnitary : Matrix d d ℂ) ∈ unitaryGroup d ℂ := hX'.eigenvectorUnitary.2
  obtain ⟨V, hVdef⟩ : ∃ V, V = (hX'.eigenvectorUnitary : Matrix d d ℂ) := ⟨_, rfl⟩
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = hX'.eigenvalues := ⟨_, rfl⟩
  rw [← hVdef, ← hμdef] at hspec0
  rw [← hVdef] at hV
  have hspec : X' = cd V (fun i => (μ i : ℂ)) := hspec0
  -- d is nonempty
  have hne : (Finset.univ : Finset d).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    have hemp : rayleighSet X' = ∅ := by
      ext r
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨v, hv, -⟩
      have : star v ⬝ᵥ v = 0 := by
        simp [dotProduct, hcon]
      rw [this] at hv
      exact zero_ne_one hv
    unfold specSeminorm lamMax lamMin at hsn
    rw [hemp, Real.sSup_empty, Real.sInf_empty] at hsn
    norm_num at hsn
  obtain ⟨k0, -, hk0⟩ := Finset.exists_min_image Finset.univ μ hne
  obtain ⟨k1, -, hk1⟩ := Finset.exists_max_image Finset.univ μ hne
  have hb := rayleigh_bounds V hV μ k0 k1 (fun k => hk0 k (Finset.mem_univ k))
    (fun k => hk1 k (Finset.mem_univ k))
  have hgap : μ k1 - μ k0 = 1 := by
    rw [hspec] at hsn
    unfold specSeminorm lamMax lamMin at hsn
    rw [hb.2.csSup_eq, hb.1.csInf_eq] at hsn
    exact hsn
  refine ⟨cd V (fun i => ((μ i - μ k0 : ℝ) : ℂ)), ?_, ?_⟩
  · intro i j
    rw [cd_apply]
    calc ‖∑ k, V i k * ((μ k - μ k0 : ℝ) : ℂ) * star (V j k)‖
        ≤ ∑ k, ‖V i k * ((μ k - μ k0 : ℝ) : ℂ) * star (V j k)‖ := norm_sum_le _ _
      _ ≤ ∑ _k : d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
          have e1 := unitary_entry_le hV i k
          have e2 := unitary_entry_le hV j k
          have e3 : |μ k - μ k0| ≤ 1 := by
            rw [abs_le]
            constructor
            · linarith [hk0 k (Finset.mem_univ k)]
            · linarith [hk1 k (Finset.mem_univ k)]
          have := norm_nonneg (V i k)
          have := norm_nonneg (V j k)
          have := abs_nonneg (μ k - μ k0)
          calc ‖V i k‖ * |μ k - μ k0| * ‖V j k‖ ≤ 1 * 1 * 1 := by gcongr
            _ = 1 := by ring
      _ = (Fintype.card d : ℝ) := by simp
  · funext θ
    unfold expFam
    have hX'Y : X' = cd V (fun i => ((μ i - μ k0 : ℝ) : ℂ)) + ((μ k0 : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
      rw [hspec, ← cd_const hV, cd_add]
      congr 1
      ext i
      push_cast
      ring
    have hHerm : (X + (θ : ℂ) • cd V (fun i => ((μ i - μ k0 : ℝ) : ℂ))).IsHermitian := by
      apply hX.add
      rw [cd_smul]
      have : (fun i => (θ : ℂ) * ((μ i - μ k0 : ℝ) : ℂ)) = fun i => ((θ * (μ i - μ k0) : ℝ) : ℂ) := by
        ext i; push_cast; ring
      rw [this]
      exact cd_isHermitian V _
    have := (PlanckThermal.seminorm_props (d := d)).2.2.2 1 (θ * μ k0) _ hHerm
    rw [← this, hX'Y]
    congr 1
    rw [smul_add, smul_smul, add_assoc]
    congr 2
    push_cast
    ring

lemma sld_bound {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (hp : ∀ i, 0 < p i)
    (K : ℝ) : ∃ C : ℝ, ∀ A : Matrix d d ℂ, (∀ i j, ‖A i j‖ ≤ K) →
      sldMetric (cd U (fun i => (p i : ℂ))) A ≤ C := by
  have hH : (cd U (fun i => (p i : ℂ))).IsHermitian := cd_isHermitian U p
  have hPD := cd_posDef hU p hp
  have hW : (hH.eigenvectorUnitary : Matrix d d ℂ) ∈ unitaryGroup d ℂ := hH.eigenvectorUnitary.2
  have hlam : ∀ i, 0 < hH.eigenvalues i := fun i => hPD.eigenvalues_pos i
  set c : ℝ := (Fintype.card d : ℝ)
  refine ⟨∑ i, ∑ j, 2 * (K * (c * c)) ^ 2 / (hH.eigenvalues i + hH.eigenvalues j), ?_⟩
  intro A hA
  unfold sldMetric
  rw [dif_pos hH]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hne : hH.eigenvalues i + hH.eigenvalues j ≠ 0 := (add_pos (hlam i) (hlam j)).ne'
  have hpos : 0 < hH.eigenvalues i + hH.eigenvalues j := add_pos (hlam i) (hlam j)
  rw [if_neg hne]
  apply div_le_div_of_nonneg_right _ hpos.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  have hK0 : 0 ≤ K := by
    by_contra hneg
    push Not at hneg
    obtain ⟨a⟩ : Nonempty d := ⟨i⟩
    have := hA a a
    linarith [norm_nonneg (A a a)]
  have hent : ‖(((hH.eigenvectorUnitary : Matrix d d ℂ))ᴴ * A *
      (hH.eigenvectorUnitary : Matrix d d ℂ)) i j‖ ≤ K * (c * c) := by
    simp only [Matrix.mul_apply]
    calc ‖∑ l, (∑ k, ((hH.eigenvectorUnitary : Matrix d d ℂ))ᴴ i k * A k l) *
          (hH.eigenvectorUnitary : Matrix d d ℂ) l j‖
        ≤ ∑ l, ∑ k, ‖((hH.eigenvectorUnitary : Matrix d d ℂ))ᴴ i k‖ * ‖A k l‖ *
            ‖(hH.eigenvectorUnitary : Matrix d d ℂ) l j‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [norm_mul]
          calc ‖∑ k, ((hH.eigenvectorUnitary : Matrix d d ℂ))ᴴ i k * A k l‖ *
                ‖(hH.eigenvectorUnitary : Matrix d d ℂ) l j‖
              ≤ (∑ k, ‖((hH.eigenvectorUnitary : Matrix d d ℂ))ᴴ i k * A k l‖) *
                ‖(hH.eigenvectorUnitary : Matrix d d ℂ) l j‖ :=
                mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)
            _ = _ := by rw [Finset.sum_mul]; simp only [norm_mul]
      _ ≤ ∑ _l : d, ∑ _k : d, K := by
          refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun k _ => ?_
          have e1 : ‖((hH.eigenvectorUnitary : Matrix d d ℂ))ᴴ i k‖ ≤ 1 := by
            rw [Matrix.conjTranspose_apply, norm_star]; exact unitary_entry_le hW k i
          have e2 := unitary_entry_le hW l j
          have := norm_nonneg (((hH.eigenvectorUnitary : Matrix d d ℂ))ᴴ i k)
          have := norm_nonneg (A k l)
          calc ‖((hH.eigenvectorUnitary : Matrix d d ℂ))ᴴ i k‖ * ‖A k l‖ *
                ‖(hH.eigenvectorUnitary : Matrix d d ℂ) l j‖ ≤ 1 * K * 1 := by
                gcongr
                exact hA k l
            _ = K := by ring
      _ = K * (c * c) := by simp [Finset.sum_const, Finset.card_univ]; ring
  have h0 := norm_nonneg ((((hH.eigenvectorUnitary : Matrix d d ℂ))ᴴ * A *
      (hH.eigenvectorUnitary : Matrix d d ℂ)) i j)
  exact pow_le_pow_left₀ h0 hent 2

lemma chiSet_bdd {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) :
    BddAbove {x : ℝ | ∃ X' : Matrix d d ℂ, X'.IsHermitian ∧ specSeminorm X' = 1 ∧
      x = Real.sqrt (qfi (expFam (-(cfc Real.log (cd U (fun i => (p i : ℂ))))) X') 0)} := by
  rw [cfc_cd hU p Real.log, cd_neg]
  obtain ⟨K, hK⟩ := deriv_bound hU p hp hsum
  obtain ⟨C, hC⟩ := sld_bound hU p hp K
  refine ⟨Real.sqrt C, ?_⟩
  rintro x ⟨X', hX', hsn, rfl⟩
  have hXH : (cd U (fun i => -((Real.log (p i) : ℝ) : ℂ))).IsHermitian := by
    have : (fun i => -((Real.log (p i) : ℝ) : ℂ)) = fun i => ((-Real.log (p i) : ℝ) : ℂ) := by
      ext i; push_cast; ring
    rw [this]; exact cd_isHermitian U _
  obtain ⟨Y, hYb, hYeq⟩ := reduce_dir _ hXH X' hX' hsn
  unfold qfi
  rw [hYeq]
  have h0 : expFam (cd U (fun i => -((Real.log (p i) : ℝ) : ℂ))) Y 0 = cd U (fun i => (p i : ℂ)) := by
    unfold expFam
    rw [Complex.ofReal_zero, zero_smul, add_zero]
    have : (fun i => -((Real.log (p i) : ℝ) : ℂ)) = fun i => ((-Real.log (p i) : ℝ) : ℂ) := by
      ext i; push_cast; ring
    rw [this, gibbs_cd hU]
    congr 1
    ext i
    have h2 : ∀ j, Real.exp (-1 * -Real.log (p j)) = p j := by
      intro j; rw [show -1 * -Real.log (p j) = Real.log (p j) by ring, Real.exp_log (hp j)]
    simp only [h2, hsum, div_one]
  rw [h0]
  exact Real.sqrt_le_sqrt (hC _ (hK Y hYb))

/-- The diagonal bound `√(P(1−P)) ≤ χ̃(ρ)` for a full-rank `ρ = U diag(p) U†` and any coarse
graining `I`. -/
lemma chi_lower {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) (I : Finset d) :
    Real.sqrt ((∑ i ∈ I, p i) * (1 - ∑ i ∈ I, p i)) ≤ chiTildeRho (cd U (fun i => (p i : ℂ))) := by
  unfold chiTildeRho
  by_cases hI : I.Nonempty ∧ Iᶜ.Nonempty
  · obtain ⟨hI₁, hI₀⟩ := hI
    apply le_csSup (chiSet_bdd hU p hp hsum)
    refine ⟨cd U (fun i => ((if i ∈ I then 1 else 0 : ℝ) : ℂ)), cd_isHermitian U _, ?_, ?_⟩
    · rw [seminorm_ind U hU I hI₁ hI₀ 1, abs_one]
    · rw [qfi_ind hU p hp hsum I]
  · -- P (1 - P) = 0
    have hP : (∑ i ∈ I, p i) * (1 - ∑ i ∈ I, p i) = 0 := by
      rcases not_and_or.mp hI with h | h
      · rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [h, Finset.sum_empty, zero_mul]
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
        rw [h, hsum, sub_self, mul_zero]
    rw [hP, Real.sqrt_zero]
    apply Real.sSup_nonneg
    rintro x ⟨X', -, -, rfl⟩
    exact Real.sqrt_nonneg _

end ChiAux

namespace ChiAux

lemma exists_mid {d : Type} [Fintype d] [DecidableEq d] (p : d → ℝ) (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) (hp0 : ∀ i, p i ≤ 2 / 3) :
    ∃ I : Finset d, 1 / 3 ≤ ∑ i ∈ I, p i ∧ ∑ i ∈ I, p i ≤ 2 / 3 := by
  classical
  let F : Finset (Finset d) := (Finset.univ : Finset d).powerset.filter
    (fun S => ∑ i ∈ S, p i ≤ 2 / 3)
  have hF : F.Nonempty := ⟨∅, by
    simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and,
      Finset.sum_empty]
    norm_num⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image F (fun S => ∑ i ∈ S, p i) hF
  have hS' : ∑ i ∈ S, p i ≤ 2 / 3 := (Finset.mem_filter.mp hS).2
  by_cases hlow : 1 / 3 ≤ ∑ i ∈ S, p i
  · exact ⟨S, hlow, hS'⟩
  · push Not at hlow
    have hout : ∃ j, j ∉ S := by
      by_contra hcon
      push Not at hcon
      have : S = Finset.univ := Finset.eq_univ_of_forall hcon
      rw [this, hsum] at hlow
      norm_num at hlow
    obtain ⟨j, hj⟩ := hout
    have hbig : 2 / 3 < ∑ i ∈ S, p i + p j := by
      by_contra hcon
      push Not at hcon
      have hmem : insert j S ∈ F := by
        simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
        rw [Finset.sum_insert hj]
        linarith
      have := hmax _ hmem
      rw [Finset.sum_insert hj] at this
      linarith [hp j]
    exact ⟨{j}, by rw [Finset.sum_singleton]; linarith, by rw [Finset.sum_singleton]; exact hp0 j⟩

end ChiAux

open PlanckThermal in
theorem solution {d : Type} [Fintype d] [DecidableEq d] (β : ℝ) (hβ : 0 < β) (H : Matrix d d ℂ)
    (U : Matrix d d ℂ) (hU : U ∈ Matrix.unitaryGroup d ℂ) (E : d → ℝ)
    (hH : H = U * Matrix.diagonal (fun i => (E i : ℂ)) * Uᴴ) (i₀ i₁ : d) (hi : i₀ ≠ i₁)
    (h0 : ∀ j, E i₀ ≤ E j) (h1 : ∀ j, j ≠ i₀ → E i₁ ≤ E j) :
    Real.exp (-β * E i₀) / (∑ j, Real.exp (-β * E j)) ≤
        1 / (1 + Real.exp (-β * (E i₁ - E i₀))) ∧
    (β * (E i₁ - E i₀) ≤ 1 →
        Real.sqrt (Real.exp 1) / (1 + Real.exp 1) ≤ chiTildeRho (gibbs β H)) := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ j, Real.exp (-β * E j) := ⟨_, rfl⟩
  rw [← hZ]
  have hZge : Real.exp (-β * E i₀) + Real.exp (-β * E i₁) ≤ Z := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i₀, i₁})
      (fun j _ _ => (Real.exp_pos (-β * E j)).le)
    rw [Finset.sum_pair hi] at this
    rw [hZ]; exact this
  have hZpos : 0 < Z := lt_of_lt_of_le (by positivity) hZge
  have ha : Real.exp (-β * E i₀) / Z ≤ 1 / (1 + Real.exp (-β * (E i₁ - E i₀))) := by
    have hrw : 1 / (1 + Real.exp (-β * (E i₁ - E i₀))) =
        Real.exp (-β * E i₀) / (Real.exp (-β * E i₀) + Real.exp (-β * E i₁)) := by
      have e1 : Real.exp (-β * E i₁) = Real.exp (-β * E i₀) * Real.exp (-β * (E i₁ - E i₀)) := by
        rw [← Real.exp_add]; ring_nf
      rw [e1]
      have := Real.exp_pos (-β * E i₀)
      have := Real.exp_pos (-β * (E i₁ - E i₀))
      field_simp
    rw [hrw]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hZge
  refine ⟨ha, ?_⟩
  intro hgap
  have hgibbs : gibbs β H = ChiAux.cd U (fun i => ((Real.exp (-β * E i) / Z : ℝ) : ℂ)) := by
    rw [hH, hZ]; exact ChiAux.gibbs_cd hU β E
  rw [hgibbs]
  have hq : ∀ i, 0 < Real.exp (-β * E i) / Z := fun i => div_pos (Real.exp_pos _) hZpos
  have hqsum : ∑ i, Real.exp (-β * E i) / Z = 1 := by
    rw [← Finset.sum_div, ← hZ, div_self hZpos.ne']
  have hqle : ∀ i, Real.exp (-β * E i) / Z ≤ Real.exp (-β * E i₀) / Z := by
    intro i
    apply div_le_div_of_nonneg_right _ hZpos.le
    apply Real.exp_le_exp.mpr
    nlinarith [h0 i]
  have he2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  -- the target value as a square root
  have htarget : Real.sqrt (Real.exp 1) / (1 + Real.exp 1) =
      Real.sqrt (Real.exp 1 / (1 + Real.exp 1) ^ 2) := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
  rw [htarget]
  by_cases hq0 : Real.exp (-β * E i₀) / Z ≤ 2 / 3
  · obtain ⟨I, hI1, hI2⟩ := ChiAux.exists_mid _ hq hqsum (fun i => (hqle i).trans hq0)
    have hlow := ChiAux.chi_lower hU _ hq hqsum I
    refine le_trans ?_ hlow
    apply Real.sqrt_le_sqrt
    have h29 : (2 : ℝ) / 9 ≤ (∑ i ∈ I, Real.exp (-β * E i) / Z) *
        (1 - ∑ i ∈ I, Real.exp (-β * E i) / Z) := by nlinarith
    have hval : Real.exp 1 / (1 + Real.exp 1) ^ 2 ≤ 2 / 9 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  · push Not at hq0
    have hlow := ChiAux.chi_lower hU _ hq hqsum {i₀}
    refine le_trans ?_ hlow
    apply Real.sqrt_le_sqrt
    rw [Finset.sum_singleton]
    set P := Real.exp (-β * E i₀) / Z with hP
    set t := Real.exp 1 / (1 + Real.exp 1) with ht
    have hPt : P ≤ t := by
      refine ha.trans ?_
      have hexp : Real.exp (-1) ≤ Real.exp (-β * (E i₁ - E i₀)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h1e : 1 / (1 + Real.exp (-1)) = t := by
        rw [ht, Real.exp_neg]
        field_simp
        ring
      rw [← h1e]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      linarith
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_one (by positivity)]; linarith
    have ht2 : (1 : ℝ) / 2 ≤ t := by
      rw [ht, le_div_iff₀ (by positivity)]; linarith
    have heq : Real.exp 1 / (1 + Real.exp 1) ^ 2 = t * (1 - t) := by
      rw [ht]
      field_simp
      ring
    rw [heq]
    nlinarith
