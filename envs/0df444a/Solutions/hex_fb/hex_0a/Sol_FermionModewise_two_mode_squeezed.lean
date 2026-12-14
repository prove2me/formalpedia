-- Prove2me | solution 1 for FermionModewise.two_mode_squeezed
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:53.43222+00:00
-- url     : https://prove2.me/submissions/5dc3bef6-3fcf-46d5-bcc2-7af01f0518c6

import Mathlib
import Definitions.hex_c7.hex_6c.Def_FermionModewise_IsCAR
import Definitions.hex_53.hex_ea.Def_FermionModewise_majorana
import Definitions.hex_4c.hex_77.Def_FermionModewise_fcm
import Definitions.hex_67.hex_75.Def_FermionModewise_pairBlock
import Definitions.hex_9f.hex_38.Def_FermionModewise_squeezeFactor
import Definitions.hex_c9.hex_cb.Def_FermionModewise_squeezeT

open Matrix FermionModewise
open Complex (I)

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
private lemma exp_on_vector {A : Matrix ι ι ℂ} {z : ℂ} {v : ι → ℂ}
    (h : A *ᵥ v = z • v) : NormedSpace.exp A *ᵥ v = Complex.exp z • v := by
  have hp (n : ℕ) : A ^ n *ᵥ v = z ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']
  let f : Matrix ι ι ℂ →+ (ι → ℂ) :=
    { toFun := fun M => M *ᵥ v
      map_zero' := zero_mulVec v
      map_add' := fun M N => add_mulVec M N v }
  have hf : Continuous f := continuous_id.matrix_mulVec continuous_const
  rw [Complex.exp_eq_exp_ℂ]
  refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map f hf).unique ?_
  refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const v).congr_fun ?_
  intro n
  change ((n.factorial : ℂ)⁻¹ • A ^ n) *ᵥ v = ((n.factorial : ℂ)⁻¹ • z ^ n) • v
  rw [smul_mulVec, hp, smul_smul, smul_eq_mul]

private lemma rotate_vacuum (K : Matrix ι ι ℂ) (v w : ι → ℂ)
    (hv : K *ᵥ v = w) (hw : K *ᵥ w = -v) (θ : ℝ) :
    NormedSpace.exp (-(θ : ℂ) • K) *ᵥ v =
      (Real.cos θ : ℂ) • v - (Real.sin θ : ℂ) • w := by
  have hp : (-(θ : ℂ) • K) *ᵥ (v + I • w) = ((θ : ℂ) * I) • (v + I • w) := by
    rw [smul_mulVec, mulVec_add, mulVec_smul, hv, hw, mul_smul, smul_add I,
      smul_smul I I, Complex.I_mul_I, neg_one_smul]
    module
  have hm : (-(θ : ℂ) • K) *ᵥ (v - I • w) = (-(θ : ℂ) * I) • (v - I • w) := by
    rw [smul_mulVec, mulVec_sub, mulVec_smul, hv, hw, mul_smul, smul_sub I,
      smul_smul I I, Complex.I_mul_I, neg_one_smul]
    module
  have ep := exp_on_vector hp
  have em := exp_on_vector hm
  simp only [mulVec_add, mulVec_sub, mulVec_smul, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    smul_add, smul_sub, add_smul, mul_smul, neg_smul] at ep em
  simp only [smul_smul I I, Complex.I_mul_I, neg_one_smul, smul_neg] at ep em
  rw [neg_smul]
  funext i
  have h₁ := congrFun ep i
  have h₂ := congrFun em i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h₁ h₂ ⊢
  linear_combination h₁ / 2 + h₂ / 2

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
private lemma unitary_squeeze {a b : Matrix ι ι ℂ} (h : a * b + b * a = 0)
    (hd : bᴴ * aᴴ + aᴴ * bᴴ = 0) (θ : ℝ) : squeezeT a b θ ∈ Matrix.unitaryGroup ι ℂ := by
  unfold squeezeT
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_smul, star_neg,
    Complex.star_def, Complex.conj_ofReal, conjTranspose_add, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose,
    eq_neg_of_add_eq_zero_right h, eq_neg_of_add_eq_zero_left hd, ← neg_add_rev, smul_neg]

omit [DecidableEq ι] in
private lemma anticommute_vec {A B : Matrix ι ι ℂ} (h : A * B + B * A = 0)
    (v : ι → ℂ) : A *ᵥ B *ᵥ v = -(B *ᵥ A *ᵥ v) := by
  rw [mulVec_mulVec, mulVec_mulVec, eq_neg_of_add_eq_zero_left h, neg_mulVec]

private lemma restore_vac {A : Matrix ι ι ℂ} (h : A * Aᴴ + Aᴴ * A = 1)
    {v : ι → ℂ} (hv : A *ᵥ v = 0) : A *ᵥ Aᴴ *ᵥ v = v := by
  have he := congrArg (fun M : Matrix ι ι ℂ => M *ᵥ v) h
  simpa only [add_mulVec, ← mulVec_mulVec, hv, mulVec_zero, add_zero, one_mulVec] using he

omit [DecidableEq ι] in
private lemma create_twice {A : Matrix ι ι ℂ} (h : A * A + A * A = 0)
    (v : ι → ℂ) : Aᴴ *ᵥ Aᴴ *ᵥ v = 0 := by
  have hs : A * A = 0 := by
    ext i j
    exact add_self_eq_zero.mp (congrArg (fun M : Matrix ι ι ℂ => M i j) h)
  rw [mulVec_mulVec, ← conjTranspose_mul, hs, conjTranspose_zero, zero_mulVec]

end

private lemma hermitian_majorana {ι μ : Type} (c : μ → Matrix ι ι ℂ) (p : μ × Fin 2) :
    (majorana c p)ᴴ = majorana c p := by
  unfold majorana
  split
  · rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  · rw [conjTranspose_smul, Complex.star_def, Complex.conj_I, conjTranspose_sub,
      conjTranspose_conjTranspose, neg_smul, ← smul_neg, neg_sub]

private lemma commutator_im (z : ℂ) :
    ((1 / (2 * I)) * (z - star z)).re = z.im := by
  norm_num [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]
  ring

private lemma fcm_entry {ι ν : Type} [Fintype ι] (γ : ν → Matrix ι ι ℂ)
    (h : ∀ p, (γ p)ᴴ = γ p) (ψ : ι → ℂ) (p q : ν) :
    fcm γ ψ p q = (star (γ p *ᵥ ψ) ⬝ᵥ (γ q *ᵥ ψ)).im := by
  have he (i j : ν) : star ψ ⬝ᵥ ((γ i * γ j) *ᵥ ψ) =
      star (γ i *ᵥ ψ) ⬝ᵥ (γ j *ᵥ ψ) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec, h]
  rw [fcm, of_apply, sub_mulVec, dotProduct_sub, he, he,
    star_dotProduct (γ q *ᵥ ψ) (γ p *ᵥ ψ), commutator_im]

private lemma orthonormal_dot {ι : Type} [Fintype ι] {x y : ι → ℂ}
    (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) (hxy : star x ⬝ᵥ y = 0)
    (c d e f : ℂ) :
    star (c • x + d • y) ⬝ᵥ (e • x + f • y) = star c * e + star d * f := by
  have hyx : star y ⬝ᵥ x = 0 := by rw [star_dotProduct, hxy, star_zero]
  simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, hx, hy, hxy, hyx, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  ring

private noncomputable def coeffX (c s : ℂ) : Fin 4 → ℂ := ![c, -(I * c), s, I * s]
private noncomputable def coeffY (c s : ℂ) : Fin 4 → ℂ := ![-s, -(I * s), c, -(I * c)]

private lemma majorana_action {ι : Type} [Fintype ι] (a b : Matrix ι ι ℂ)
    (ψ x y : ι → ℂ) (c s : ℂ)
    (ha : a *ᵥ ψ = -(s • y)) (ha' : aᴴ *ᵥ ψ = c • x)
    (hb : b *ᵥ ψ = s • x) (hb' : bᴴ *ᵥ ψ = c • y) (p : Fin 2 × Fin 2) :
    majorana ![a, b] p *ᵥ ψ =
      coeffX c s (finProdFinEquiv p) • x + coeffY c s (finProdFinEquiv p) • y := by
  obtain ⟨m, r⟩ := p
  fin_cases m <;> fin_cases r
  · change (a + aᴴ) *ᵥ ψ = c • x + (-s) • y
    rw [add_mulVec, ha, ha', neg_smul, add_comm]
  · change (I • (a - aᴴ)) *ᵥ ψ = -(I * c) • x + -(I * s) • y
    rw [smul_mulVec, sub_mulVec, ha, ha']
    module
  · change (b + bᴴ) *ᵥ ψ = s • x + c • y
    rw [add_mulVec, hb, hb']
  · change (I • (b - bᴴ)) *ᵥ ψ = (I * s) • x + -(I * c) • y
    rw [smul_mulVec, sub_mulVec, hb, hb']
    module

private lemma coeff_block (θ : ℝ) (p q : Fin 2 × Fin 2) :
    (star (coeffX (Real.cos θ) (Real.sin θ) (finProdFinEquiv p)) *
        coeffX (Real.cos θ) (Real.sin θ) (finProdFinEquiv q) +
      star (coeffY (Real.cos θ) (Real.sin θ) (finProdFinEquiv p)) *
        coeffY (Real.cos θ) (Real.sin θ) (finProdFinEquiv q)).im =
      pairBlock (Real.cos (2 * θ)) (Real.sin (2 * θ)) p q := by
  rw [pairBlock, submatrix_apply, Real.cos_two_mul', Real.sin_two_mul]
  generalize Real.cos θ = c
  generalize Real.sin θ = s
  generalize finProdFinEquiv p = i
  generalize finProdFinEquiv q = j
  fin_cases i <;> fin_cases j <;>
    simp [coeffX, coeffY, Complex.mul_im, Complex.mul_re] <;> ring

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (a b : Matrix ι ι ℂ)
    (hab : IsCAR ![a, b]) (vac : ι → ℂ) (hvac : star vac ⬝ᵥ vac = 1)
    (ha : a *ᵥ vac = 0) (hb : b *ᵥ vac = 0) (θ : ℝ) :
    squeezeT a b θ ∈ Matrix.unitaryGroup ι ℂ ∧
      squeezeT a b θ *ᵥ vac = squeezeFactor a b θ *ᵥ vac ∧
      fcm (majorana ![a, b]) (squeezeFactor a b θ *ᵥ vac) =
        pairBlock (Real.cos (2 * θ)) (Real.sin (2 * θ)) := by
  have h : a * b + b * a = 0 := hab.1 0 1
  have hd : bᴴ * aᴴ + aᴴ * bᴴ = 0 := by
    simpa only [conjTranspose_add, conjTranspose_mul, conjTranspose_zero] using
      congrArg Matrix.conjTranspose h
  refine ⟨unitary_squeeze h hd θ, ?_⟩
  have haa : a * aᴴ + aᴴ * a = 1 := hab.2 0 0
  have hbb : b * bᴴ + bᴴ * b = 1 := hab.2 1 1
  have hab' : a * bᴴ + bᴴ * a = 0 := hab.2 0 1
  have hba' : b * aᴴ + aᴴ * b = 0 := hab.2 1 0
  let x := aᴴ *ᵥ vac
  let y := bᴴ *ᵥ vac
  let w := aᴴ *ᵥ y
  have hax : a *ᵥ x = vac := restore_vac haa ha
  have hby : b *ᵥ y = vac := restore_vac hbb hb
  have hay : a *ᵥ y = 0 := by
    rw [show y = bᴴ *ᵥ vac from rfl, anticommute_vec hab', ha, mulVec_zero, neg_zero]
  have haw : a *ᵥ w = y := restore_vac haa hay
  have hbw : b *ᵥ w = -x := by
    rw [show w = aᴴ *ᵥ y from rfl, anticommute_vec hba', hby]
  have hadw : aᴴ *ᵥ w = 0 := create_twice (A := a) (hab.1 0 0) y
  have hbdw : bᴴ *ᵥ w = 0 := by
    have hdy : bᴴ *ᵥ y = 0 := create_twice (A := b) (hab.1 1 1) vac
    rw [show w = aᴴ *ᵥ y from rfl, anticommute_vec hd, hdy, mulVec_zero, neg_zero]
  have hψ : squeezeFactor a b θ *ᵥ vac =
      (Real.cos θ : ℂ) • vac - (Real.sin θ : ℂ) • w := by
    rw [squeezeFactor, sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec]
  rw [hψ]
  constructor
  · apply rotate_vacuum (aᴴ * bᴴ + a * b) vac w
    · rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hb, mulVec_zero, add_zero]
    · rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hbdw, mulVec_zero, zero_add, hbw,
        mulVec_neg, hax]
  · have hx : star x ⬝ᵥ x = 1 := by
      change star (aᴴ *ᵥ vac) ⬝ᵥ x = 1
      rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, hax, hvac]
    have hy : star y ⬝ᵥ y = 1 := by
      change star (bᴴ *ᵥ vac) ⬝ᵥ y = 1
      rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, hby, hvac]
    have hxy : star x ⬝ᵥ y = 0 := by
      change star (aᴴ *ᵥ vac) ⬝ᵥ y = 0
      rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, hay, dotProduct_zero]
    have act := majorana_action a b ((Real.cos θ : ℂ) • vac - (Real.sin θ : ℂ) • w)
      x y (Real.cos θ) (Real.sin θ)
      (by rw [mulVec_sub, mulVec_smul, mulVec_smul, ha, haw, smul_zero, zero_sub])
      (by rw [mulVec_sub, mulVec_smul, mulVec_smul, hadw, smul_zero, sub_zero])
      (by rw [mulVec_sub, mulVec_smul, mulVec_smul, hb, hbw, smul_zero, smul_neg,
        zero_sub, neg_neg])
      (by rw [mulVec_sub, mulVec_smul, mulVec_smul, hbdw, smul_zero, sub_zero])
    ext p q
    rw [fcm_entry _ (hermitian_majorana _), act, act, orthonormal_dot hx hy hxy]
    exact coeff_block θ p q
