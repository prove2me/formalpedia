-- Prove2me | solution 1 for QCapStrongConverse.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:38:09.109882+00:00
-- url     : https://prove2.me/submissions/6dc6919f-af47-4a13-83a3-70fb1e41ff68

import Mathlib
import Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace QCapStrongConverse
namespace L11

section Quad

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

lemma quadX (ψ v : A × B → ℂ) :
    star v ⬝ᵥ (vecMulVec ψ (star ψ) *ᵥ v) = (((‖star v ⬝ᵥ ψ‖ ^ 2 : ℝ)) : ℂ) := by
  have h1 : vecMulVec ψ (star ψ) *ᵥ v = (star ψ ⬝ᵥ v) • ψ := by
    ext p
    simp [mulVec, vecMulVec_apply, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
  have h2 : star ψ ⬝ᵥ v = star (star v ⬝ᵥ ψ) := by
    simp [dotProduct, mul_comm]
  rw [h1, dotProduct_smul, smul_eq_mul, h2, Complex.ofReal_pow, Complex.star_def,
    Complex.conj_mul']

lemma rot3' {α β γ M : Type*} [AddCommMonoid M] [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_comm]

lemma kron_one_mulVec (M : Matrix B B ℂ) (v : A × B → ℂ) (a : A) (b : B) :
    (((1 : Matrix A A ℂ) ⊗ₖ M) *ᵥ v) (a, b) = ∑ b', M b b' * v (a, b') := by
  simp [mulVec, dotProduct, kroneckerMap_apply, one_apply, Fintype.sum_prod_type, ite_mul,
    Finset.sum_ite_eq]

lemma quadY (ψ v : A × B → ℂ) :
    star v ⬝ᵥ (((1 : Matrix A A ℂ) ⊗ₖ ptraceLeft (vecMulVec ψ (star ψ))) *ᵥ v) =
      ∑ a, ∑ a', (((‖∑ b, star (v (a, b)) * ψ (a', b)‖ ^ 2 : ℝ)) : ℂ) := by
  simp only [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, map_mul]
  simp only [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [kron_one_mulVec, ptraceLeft, vecMulVec_apply, Pi.star_apply, Complex.star_def,
    Complex.conj_conj, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [rot3']
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ =>
    Finset.sum_congr rfl (fun a' _ => ?_)))
  ring

lemma rank1_le (ψ v : A × B → ℂ) :
    ‖star v ⬝ᵥ ψ‖ ^ 2 ≤ (Fintype.card A : ℝ) * ∑ a, ∑ a', ‖∑ b, star (v (a, b)) * ψ (a', b)‖ ^ 2 := by
  have h1 : star v ⬝ᵥ ψ = ∑ a, ∑ b, star (v (a, b)) * ψ (a, b) := by
    simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply]
  rw [h1]
  have h2 : ‖∑ a, ∑ b, star (v (a, b)) * ψ (a, b)‖ ≤ ∑ a, ‖∑ b, star (v (a, b)) * ψ (a, b)‖ :=
    norm_sum_le _ _
  have h3 : (∑ a, ‖∑ b, star (v (a, b)) * ψ (a, b)‖) ^ 2 ≤
      (Fintype.card A : ℝ) * ∑ a, ‖∑ b, star (v (a, b)) * ψ (a, b)‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun a => ‖∑ b, star (v (a, b)) * ψ (a, b)‖)
    simpa [Finset.card_univ] using this
  have h4 : ∑ a, ‖∑ b, star (v (a, b)) * ψ (a, b)‖ ^ 2 ≤
      ∑ a, ∑ a', ‖∑ b, star (v (a, b)) * ψ (a', b)‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro a _
    exact Finset.single_le_sum (f := fun a' => ‖∑ b, star (v (a, b)) * ψ (a', b)‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ a)
  have h5 : ‖∑ a, ∑ b, star (v (a, b)) * ψ (a, b)‖ ^ 2 ≤
      (∑ a, ‖∑ b, star (v (a, b)) * ψ (a, b)‖) ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hc : (0 : ℝ) ≤ Fintype.card A := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h4 hc]

lemma ptraceLeft_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix (A × B) (A × B) ℂ) :
    ptraceLeft (∑ k ∈ s, M k) = ∑ k ∈ s, ptraceLeft (M k) := by
  ext b b'
  simp only [ptraceLeft, Matrix.sum_apply]
  rw [Finset.sum_comm]

lemma one_kron_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix B B ℂ) :
    ((1 : Matrix A A ℂ) ⊗ₖ ∑ k ∈ s, M k) = ∑ k ∈ s, ((1 : Matrix A A ℂ) ⊗ₖ M k) := by
  ext x y
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

lemma rho_le (ρ : Matrix (A × B) (A × B) ℂ) (hρ : ρ.PosSemidef) :
    ρ ≤ (Fintype.card A : ℝ) • ((1 : Matrix A A ℂ) ⊗ₖ ptraceLeft ρ) := by
  obtain ⟨r, ψ, hψ⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hρ
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hYH : ((1 : Matrix A A ℂ) ⊗ₖ ptraceLeft ρ).IsHermitian := by
    have hB : (ptraceLeft ρ).IsHermitian := by
      ext b b'
      simp only [ptraceLeft, conjTranspose_apply, star_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have := congrFun (congrFun hρ.1 (a, b)) (a, b')
      rw [conjTranspose_apply] at this
      exact this
    show ((1 : Matrix A A ℂ) ⊗ₖ ptraceLeft ρ)ᴴ = _
    rw [Matrix.conjTranspose_kronecker, conjTranspose_one, hB.eq]
  refine ⟨?_, ?_⟩
  · show (((Fintype.card A : ℝ) • ((1 : Matrix A A ℂ) ⊗ₖ ptraceLeft ρ)) - ρ)ᴴ = _
    rw [conjTranspose_sub, conjTranspose_smul, star_trivial, hYH.eq, hρ.1.eq]
  · intro x
    rw [hψ]
    rw [ptraceLeft_sum, one_kron_sum, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.sum_mulVec, Matrix.sum_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_sum,
      dotProduct_sum]
    simp only [quadX, quadY]
    have key : ∑ k, ‖star x ⬝ᵥ ψ k‖ ^ 2 ≤ (Fintype.card A : ℝ) *
        ∑ k, ∑ a, ∑ a', ‖∑ b, star (x (a, b)) * ψ k (a', b)‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun k _ => rank1_le (ψ k) x)
    have : (Fintype.card A : ℝ) • ∑ k, ∑ a, ∑ a', (((‖∑ b, star (x (a, b)) * ψ k (a', b)‖ ^ 2 : ℝ)) : ℂ) -
        ∑ k, (((‖star x ⬝ᵥ ψ k‖ ^ 2 : ℝ)) : ℂ) =
        (((Fintype.card A : ℝ) * ∑ k, ∑ a, ∑ a', ‖∑ b, star (x (a, b)) * ψ k (a', b)‖ ^ 2 -
          ∑ k, ‖star x ⬝ᵥ ψ k‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [Complex.real_smul, Complex.ofReal_natCast]
    rw [this]
    exact Complex.zero_le_real.mpr (by linarith)

end Quad

section Vec

variable {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

lemma cs_sum {T : Type*} [Fintype T] (a b : T → ℂ) :
    ‖∑ t, a t * star (b t)‖ ≤ Real.sqrt (∑ t, ‖a t‖ ^ 2) * Real.sqrt (∑ t, ‖b t‖ ^ 2) := by
  calc ‖∑ t, a t * star (b t)‖ ≤ ∑ t, ‖a t‖ * ‖b t‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [norm_mul, norm_star]
    _ ≤ Real.sqrt (∑ t, ‖a t‖ ^ 2) * Real.sqrt (∑ t, ‖b t‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _

noncomputable def nsq (v : m → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

def ip (a b : m → ℂ) : ℂ := ∑ i, star (a i) * b i

lemma nsq_nonneg (v : m → ℂ) : 0 ≤ nsq v := Finset.sum_nonneg (fun _ _ => by positivity)

lemma ip_self (a : m → ℂ) : ip a a = (nsq a : ℂ) := by
  unfold ip nsq
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

lemma ip_cs (a b : m → ℂ) : ‖ip a b‖ ≤ Real.sqrt (nsq a) * Real.sqrt (nsq b) := by
  unfold ip nsq
  have h := cs_sum b a
  rw [mul_comm (Real.sqrt _)]
  calc ‖∑ i, star (a i) * b i‖ = ‖∑ i, b i * star (a i)‖ := by
        congr 1
        exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    _ ≤ _ := h

lemma ip_adj (A : Matrix m k ℂ) (w : k → ℂ) (u : m → ℂ) :
    ip (A *ᵥ w) u = ip w (Aᴴ *ᵥ u) := by
  unfold ip
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

lemma ip_eq_dot (a b : m → ℂ) : ip a b = star a ⬝ᵥ b := by
  simp [ip, dotProduct]

/-- from `T Tᴴ ≤ c • 1` get `‖T v‖² ≤ c ‖v‖²` -/
lemma norm_bound (T : Matrix m m ℂ) (c : ℝ) (hc : 0 ≤ c) (hT : T * Tᴴ ≤ c • (1 : Matrix m m ℂ))
    (v : m → ℂ) : nsq (T *ᵥ v) ≤ c * nsq v := by
  -- first the adjoint bound
  have hadj : ∀ u : m → ℂ, nsq (Tᴴ *ᵥ u) ≤ c * nsq u := by
    intro u
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hT)).2 u
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, ← Matrix.mulVec_mulVec, ← ip_eq_dot, ← ip_eq_dot] at hpsd
    rw [show ip u (T *ᵥ (Tᴴ *ᵥ u)) = ip (Tᴴ *ᵥ u) (Tᴴ *ᵥ u) by
      rw [ip_adj, conjTranspose_conjTranspose], ip_self, ip_self] at hpsd
    have h2 := (Complex.nonneg_iff.mp hpsd).1
    simp only [Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at h2
    linarith
  set w := T *ᵥ v with hw
  have h1 : nsq w = ‖ip v (Tᴴ *ᵥ w)‖ := by
    rw [← ip_adj, ← hw, ip_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _)]
  have h2 := ip_cs v (Tᴴ *ᵥ w)
  have h3 := hadj w
  rw [← h1] at h2
  set a := Real.sqrt (nsq w) with ha
  set b := Real.sqrt (nsq v) with hb
  have ha2 : a ^ 2 = nsq w := Real.sq_sqrt (nsq_nonneg _)
  have hb2 : b ^ 2 = nsq v := Real.sq_sqrt (nsq_nonneg _)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have h4 : Real.sqrt (nsq (Tᴴ *ᵥ w)) ≤ Real.sqrt c * a := by
    rw [ha, ← Real.sqrt_mul hc]
    exact Real.sqrt_le_sqrt h3
  have h5 : a ^ 2 ≤ b * (Real.sqrt c * a) := by
    rw [ha2]
    calc nsq w ≤ b * Real.sqrt (nsq (Tᴴ *ᵥ w)) := h2
      _ ≤ b * (Real.sqrt c * a) := mul_le_mul_of_nonneg_left h4 hb0
  have hsc : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
  have hsc0 : 0 ≤ Real.sqrt c := Real.sqrt_nonneg _
  have h6 : a ≤ b * Real.sqrt c := by
    by_cases ha' : a = 0
    · rw [ha']
      positivity
    · have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha')
      nlinarith
  rw [← ha2, ← hb2]
  nlinarith [mul_le_mul h6 h6 ha0 (by positivity)]

end Vec

section CFCs

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma gpow_eq_rpow (M : Matrix n n ℂ) (hM : 0 ≤ M) (t : ℝ) (ht : t ≠ 0) :
    gpow M t = M ^ t := by
  unfold gpow
  rw [CFC.rpow_eq_cfc_real hM]
  congr 1
  funext x
  split_ifs with h
  · rw [h, Real.zero_rpow ht]
  · rfl

lemma contOn (M : Matrix n n ℂ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ M) :=
  Set.Finite.continuousOn Matrix.finite_real_spectrum f

lemma spec_nonneg (M : Matrix n n ℂ) (hM : 0 ≤ M) (x : ℝ) (hx : x ∈ spectrum ℝ M) : 0 ≤ x :=
  spectrum_nonneg_of_nonneg hM hx

lemma gpow_herm (M : Matrix n n ℂ) (t : ℝ) : (gpow M t)ᴴ = gpow M t := by
  have h : IsSelfAdjoint (gpow M t) := by
    unfold gpow
    exact cfc_predicate _ M
  exact h

lemma gpow_sq (M : Matrix n n ℂ) (hM : 0 ≤ M) (t : ℝ) :
    gpow M (t / 2) * gpow M (t / 2) = gpow M t := by
  unfold gpow
  rw [← cfc_mul _ _ M (contOn _ _) (contOn _ _)]
  apply cfc_congr
  intro x hx
  have hx0 := spec_nonneg M hM x hx
  by_cases h : x = 0
  · simp [h]
  · simp only [if_neg h]
    rw [← Real.rpow_add (lt_of_le_of_ne hx0 (Ne.symm h))]
    ring_nf

lemma proj_le (M : Matrix n n ℂ) (hM : 0 ≤ M) (s : ℝ) :
    gpow M (-s / 2) * gpow M s * gpow M (-s / 2) ≤ 1 := by
  unfold gpow
  rw [← cfc_mul _ _ M (contOn _ _) (contOn _ _), ← cfc_mul _ _ M (contOn _ _) (contOn _ _)]
  apply cfc_le_one
  intro x hx
  have hx0 := spec_nonneg M hM x hx
  by_cases h : x = 0
  · simp [h]
  · simp only [if_neg h]
    have hxp : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h)
    rw [← Real.rpow_add hxp, ← Real.rpow_add hxp]
    ring_nf
    rw [Real.rpow_zero]

lemma smul_rpow' (Y : Matrix n n ℂ) (hY : 0 ≤ Y) (c : ℝ) (hc : 0 ≤ c) (s : ℝ) :
    (c • Y) ^ s = c ^ s • Y ^ s := by
  rw [CFC.rpow_eq_cfc_real (smul_nonneg hc hY), CFC.rpow_eq_cfc_real hY,
    ← cfc_comp_smul c (fun x : ℝ => x ^ s) Y
      (Set.Finite.continuousOn (Matrix.finite_real_spectrum.image _) _),
    ← cfc_const_mul _ _ Y (contOn _ _)]
  apply cfc_congr
  intro x hx
  simp only [smul_eq_mul]
  rw [Real.mul_rpow hc (spec_nonneg Y hY x hx)]

lemma cfc_mul' (M : Matrix n n ℂ) (f g : ℝ → ℝ) :
    cfc f M * cfc g M = cfc (fun x => f x * g x) M :=
  (cfc_mul f g M (contOn _ _) (contOn _ _)).symm

lemma loewner (X Y : Matrix n n ℂ) (hXY : X ≤ Y) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    X ^ s ≤ Y ^ s := CFC.rpow_le_rpow ⟨hs0, hs1⟩ hXY

end CFCs

section Scalar

lemma exp_conv (θ t : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Real.exp (θ * t) - 1 ≤ θ * (Real.exp t - 1) := by
  have h := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ 0) hθ0 (by linarith : 0 ≤ 1 - θ)
    (by ring : θ + (1 - θ) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  linarith

lemma abs_exp_sub_one (y : ℝ) : |Real.exp y - 1| ≤ Real.exp |y| - 1 := by
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy, abs_of_nonneg (by linarith [Real.add_one_le_exp y])]
  · have hlt : Real.exp y < 1 := Real.exp_lt_one_iff.mpr hy
    rw [abs_of_neg hy, abs_of_nonpos (by linarith)]
    have h1 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    have h2 : 0 < Real.exp y := Real.exp_pos y
    have h3 : 0 < Real.exp (-y) := Real.exp_pos _
    nlinarith [sq_nonneg (Real.exp y - Real.exp (-y))]

lemma scalar_bound (x s : ℝ) (hx : 0 < x) (hs : |s| ≤ 1) :
    (x ^ (s / 2) - 1) ^ 2 ≤ s ^ 2 * (x + 1 / x - 2) := by
  set u := Real.log x / 2 with hu
  have hxs : x ^ (s / 2) = Real.exp (s * u) := by
    rw [Real.rpow_def_of_pos hx, hu]
    ring_nf
  have hxe : x = Real.exp (2 * u) := by
    rw [hu, show 2 * (Real.log x / 2) = Real.log x by ring, Real.exp_log hx]
  have hx1 : x + 1 / x - 2 = (Real.exp u - Real.exp (-u)) ^ 2 := by
    rw [hxe]
    have e1 : Real.exp (2 * u) = Real.exp u * Real.exp u := by rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    have hpos : 0 < Real.exp u := Real.exp_pos u
    rw [e1]
    field_simp
    have e3 : Real.exp (-u) = 1 / Real.exp u := by
      field_simp
      linarith
    rw [e3]
    field_simp
    ring
  rw [hxs, hx1]
  -- |e^{su} - 1| ≤ |s| (e^{|u|} - 1) ≤ |s| |e^u - e^{-u}|
  have h1 : |Real.exp (s * u) - 1| ≤ Real.exp (|s| * |u|) - 1 := by
    have := abs_exp_sub_one (s * u)
    rwa [abs_mul] at this
  have h2 : Real.exp (|s| * |u|) - 1 ≤ |s| * (Real.exp |u| - 1) :=
    exp_conv |s| |u| (abs_nonneg s) hs
  have h3 : Real.exp |u| - 1 ≤ |Real.exp u - Real.exp (-u)| := by
    rcases le_or_gt 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0]
      have : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
      rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_neg hu0]
      have : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu0.le
      have : Real.exp u ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
      rw [abs_of_nonpos (by linarith)]
      linarith
  have h4 : |Real.exp (s * u) - 1| ≤ |s| * |Real.exp u - Real.exp (-u)| := by
    calc |Real.exp (s * u) - 1| ≤ |s| * (Real.exp |u| - 1) := h1.trans h2
      _ ≤ |s| * |Real.exp u - Real.exp (-u)| := mul_le_mul_of_nonneg_left h3 (abs_nonneg s)
  have h6 : (Real.exp (s * u) - 1) ^ 2 ≤ (|s| * |Real.exp u - Real.exp (-u)|) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h4 2
  rw [mul_pow, sq_abs, sq_abs] at h6
  exact h6

end Scalar

section Spec

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma cfc_spec (M : Matrix n n ℂ) (hM : M.IsHermitian) (f : ℝ → ℝ) :
    cfc f M = (hM.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => ((f (hM.eigenvalues i) : ℝ) : ℂ)) *
        star (hM.eigenvectorUnitary : Matrix n n ℂ) := by
  rw [hM.cfc_eq f]
  rfl

lemma trace_cfc (X Y : Matrix n n ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (f g : ℝ → ℝ) :
    (cfc f X * cfc g Y).trace = ∑ i, ∑ j, ((f (hX.eigenvalues i) * g (hY.eigenvalues j) *
      ‖(star (hX.eigenvectorUnitary : Matrix n n ℂ) * (hY.eigenvectorUnitary : Matrix n n ℂ))
        i j‖ ^ 2 : ℝ) : ℂ) := by
  rw [cfc_spec X hX f, cfc_spec Y hY g]
  set U := (hX.eigenvectorUnitary : Matrix n n ℂ) with hU
  set V := (hY.eigenvectorUnitary : Matrix n n ℂ) with hV
  set Df := diagonal (fun i => ((f (hX.eigenvalues i) : ℝ) : ℂ)) with hDf
  set Dg := diagonal (fun i => ((g (hY.eigenvalues i) : ℝ) : ℂ)) with hDg
  have h1 : (U * Df * star U * (V * Dg * star V)).trace =
      (Df * (star U * V) * Dg * (star V * U)).trace := by
    rw [show U * Df * star U * (V * Dg * star V) = U * (Df * (star U * V) * Dg * star V) by
      simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  rw [h1]
  have h2 : star V * U = star (star U * V) := by
    rw [star_mul, star_star]
  rw [h2]
  unfold Matrix.trace
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Matrix.diag, Matrix.mul_apply, hDf, hDg, diagonal_apply, star_apply]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  push_cast
  rw [← Complex.mul_conj']
  simp only [Complex.star_def, Matrix.mul_apply]
  ring

lemma W_unit (X Y : Matrix n n ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    star (star (hX.eigenvectorUnitary : Matrix n n ℂ) * (hY.eigenvectorUnitary : Matrix n n ℂ)) *
      (star (hX.eigenvectorUnitary : Matrix n n ℂ) * (hY.eigenvectorUnitary : Matrix n n ℂ)) = 1 ∧
    (star (hX.eigenvectorUnitary : Matrix n n ℂ) * (hY.eigenvectorUnitary : Matrix n n ℂ)) *
      star (star (hX.eigenvectorUnitary : Matrix n n ℂ) * (hY.eigenvectorUnitary : Matrix n n ℂ))
        = 1 := by
  have hU1 := Unitary.coe_mul_star_self hX.eigenvectorUnitary
  have hU2 := Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hV1 := Unitary.coe_mul_star_self hY.eigenvectorUnitary
  have hV2 := Unitary.coe_star_mul_self hY.eigenvectorUnitary
  simp only [Unitary.coe_star] at hU1 hU2 hV1 hV2
  constructor
  · rw [star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc (hX.eigenvectorUnitary : Matrix n n ℂ),
      hU1, Matrix.one_mul, hV2]
  · rw [star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc (hY.eigenvectorUnitary : Matrix n n ℂ),
      hV1, Matrix.one_mul, hU2]

lemma W_col (X Y : Matrix n n ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian) (j : n) :
    ∑ i, ‖(star (hX.eigenvectorUnitary : Matrix n n ℂ) * (hY.eigenvectorUnitary : Matrix n n ℂ))
      i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (W_unit X Y hX hY).1 j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h2 : ∑ i, ((‖(star (hX.eigenvectorUnitary : Matrix n n ℂ) *
      (hY.eigenvectorUnitary : Matrix n n ℂ)) i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [star_apply, Complex.ofReal_pow, ← Complex.conj_mul']
    rfl
  exact_mod_cast h2

lemma W_row (X Y : Matrix n n ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian) (i : n) :
    ∑ j, ‖(star (hX.eigenvectorUnitary : Matrix n n ℂ) * (hY.eigenvectorUnitary : Matrix n n ℂ))
      i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (W_unit X Y hX hY).2 i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h2 : ∑ j, ((‖(star (hX.eigenvectorUnitary : Matrix n n ℂ) *
      (hY.eigenvectorUnitary : Matrix n n ℂ)) i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [star_apply, Complex.ofReal_pow, ← Complex.mul_conj']
    rfl
  exact_mod_cast h2

lemma quad_spec (X : Matrix n n ℂ) (hX : X.IsHermitian) (w : n → ℂ) :
    star w ⬝ᵥ (X *ᵥ w) = ∑ i, (((hX.eigenvalues i) *
      ‖(star (hX.eigenvectorUnitary : Matrix n n ℂ) *ᵥ w) i‖ ^ 2 : ℝ) : ℂ) := by
  have hXs : X = cfc (fun x : ℝ => x) X := (cfc_id' ℝ X).symm
  conv_lhs => rw [hXs, cfc_spec X hX]
  set U := (hX.eigenvectorUnitary : Matrix n n ℂ)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← ip_eq_dot,
    show star U = Uᴴ from rfl]
  have key : ∀ z, ip w (U *ᵥ z) = ip (Uᴴ *ᵥ w) z := by
    intro z
    rw [ip_adj, conjTranspose_conjTranspose]
  rw [key]
  set y := Uᴴ *ᵥ w
  unfold ip
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mulVec_diagonal]
  push_cast
  rw [← Complex.conj_mul']
  simp only [Complex.star_def]
  ring

lemma support0 (X Y : Matrix n n ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian) (c : ℝ)
    (hXY : X ≤ c • Y) (ha : ∀ i, 0 ≤ hX.eigenvalues i) (j : n) (hb : hY.eigenvalues j = 0)
    (i : n) :
    hX.eigenvalues i * ‖(star (hX.eigenvectorUnitary : Matrix n n ℂ) *
      (hY.eigenvectorUnitary : Matrix n n ℂ)) i j‖ ^ 2 = 0 := by
  set w : n → ℂ := ⇑(hY.eigenvectorBasis j) with hw
  have hYw : Y *ᵥ w = 0 := by
    rw [hw, hY.mulVec_eigenvectorBasis j, hb, zero_smul]
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hXY)).2 w
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hYw, smul_zero, zero_sub, dotProduct_neg,
    quad_spec X hX w] at hq
  have hy : ∀ i, (star (hX.eigenvectorUnitary : Matrix n n ℂ) *ᵥ w) i =
      (star (hX.eigenvectorUnitary : Matrix n n ℂ) * (hY.eigenvectorUnitary : Matrix n n ℂ)) i j := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, hw]
    rfl
  simp only [hy] at hq
  have hle : ∑ i, hX.eigenvalues i * ‖(star (hX.eigenvectorUnitary : Matrix n n ℂ) *
      (hY.eigenvectorUnitary : Matrix n n ℂ)) i j‖ ^ 2 ≤ 0 := by
    have := (Complex.nonneg_iff.mp hq).1
    simp only [Complex.neg_re, Complex.re_sum, Complex.ofReal_re] at this
    linarith
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ hX.eigenvalues i * ‖(star (hX.eigenvectorUnitary : Matrix n n ℂ) *
      (hY.eigenvectorUnitary : Matrix n n ℂ)) i j‖ ^ 2 := fun i _ =>
    mul_nonneg (ha i) (by positivity)
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
    (le_antisymm hle (Finset.sum_nonneg hnn))
  exact h0 i (Finset.mem_univ i)

end Spec

section Aux73

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma frob_cols (M : Matrix n n ℂ) : (Mᴴ * M).trace.re = ∑ k, nsq (fun i => M i k) := by
  unfold Matrix.trace nsq
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

lemma gpow_one (M : Matrix n n ℂ) (hM : M.IsHermitian) : gpow M 1 = M := by
  unfold gpow
  have : (fun x : ℝ => if x = 0 then 0 else x ^ (1 : ℝ)) = fun x => x := by
    funext x
    split_ifs with h
    · rw [h]
    · rw [Real.rpow_one]
  rw [this]
  exact cfc_id' ℝ M

end Aux73

section TrFacts

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

lemma trace_ptraceLeft (ρ : Matrix (A × B) (A × B) ℂ) : (ptraceLeft ρ).trace = ρ.trace := by
  unfold Matrix.trace ptraceLeft
  simp only [Matrix.diag]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

lemma trace_Y (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensity ρ) :
    ((1 : Matrix A A ℂ) ⊗ₖ ptraceLeft ρ).trace = (Fintype.card A : ℂ) := by
  rw [Matrix.trace_kronecker, Matrix.trace_one, trace_ptraceLeft, hρ.2, mul_one]

end TrFacts

section P72

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

lemma card_pos_of_density (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensity ρ) :
    0 < Fintype.card A := by
  rcases Nat.eq_zero_or_pos (Fintype.card A) with h | h
  · exfalso
    have hA : IsEmpty A := Fintype.card_eq_zero_iff.mp h
    have : ρ.trace = 0 := by
      unfold Matrix.trace
      apply Finset.sum_eq_zero
      intro x _
      exact isEmptyElim x.1
    rw [hρ.2] at this
    exact one_ne_zero this
  · exact h

lemma nonneg_of_density (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensity ρ) : 0 ≤ ρ := by
  rw [Matrix.le_iff, sub_zero]
  exact hρ.1

lemma Y_nonneg (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensity ρ) :
    0 ≤ ((1 : Matrix A A ℂ) ⊗ₖ ptraceLeft ρ) := by
  have hd : (0 : ℝ) < Fintype.card A := by exact_mod_cast card_pos_of_density ρ hρ
  have h1 := (nonneg_of_density ρ hρ).trans (rho_le ρ hρ.1)
  have h2 := smul_nonneg (inv_nonneg.mpr hd.le) h1
  rwa [smul_smul, inv_mul_cancel₀ hd.ne', one_smul] at h2

lemma nsq_eq_re (u : (A × B) → ℂ) : (star u ⬝ᵥ u).re = nsq u := by
  rw [← ip_eq_dot, ip_self, Complex.ofReal_re]

theorem vec72 (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensity ρ) (s : ℝ) (hs0 : 0 < s)
    (hs1 : s ≤ 1) :
    ∀ v : (A × B) → ℂ, nsq ((gpow ((1 : Matrix A A ℂ) ⊗ₖ ptraceLeft ρ) (-s / 2) *
      gpow ρ (s / 2)) *ᵥ v) ≤ (Fintype.card A : ℝ) ^ s * nsq v := by
  set Y := ((1 : Matrix A A ℂ) ⊗ₖ ptraceLeft ρ) with hYdef
  set d : ℝ := (Fintype.card A : ℝ) with hddef
  have hd : 0 < d := by
    rw [hddef]
    exact_mod_cast card_pos_of_density ρ hρ
  have hX0 := nonneg_of_density ρ hρ
  have hY0 : 0 ≤ Y := Y_nonneg ρ hρ
  have hXY : ρ ≤ d • Y := rho_le ρ hρ.1
  have hLH := loewner _ _ hXY s hs0.le hs1
  rw [smul_rpow' Y hY0 d hd.le s] at hLH
  set P := gpow Y (-s / 2) with hPdef
  have hPs : star P = P := gpow_herm Y (-s / 2)
  have hconj := star_left_conjugate_le_conjugate hLH P
  rw [hPs] at hconj
  set T := P * gpow ρ (s / 2) with hTdef
  have hTT : T * Tᴴ = P * ρ ^ s * P := by
    rw [hTdef, Matrix.conjTranspose_mul, gpow_herm, ← Matrix.star_eq_conjTranspose, hPs,
      Matrix.mul_assoc, ← Matrix.mul_assoc (gpow ρ (s / 2)), gpow_sq ρ hX0 s,
      gpow_eq_rpow ρ hX0 s hs0.ne', ← Matrix.mul_assoc]
  have hRHS : P * (d ^ s • Y ^ s) * P ≤ (d ^ s) • (1 : Matrix (A × B) (A × B) ℂ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← gpow_eq_rpow Y hY0 s hs0.ne']
    exact smul_le_smul_of_nonneg_left (proj_le Y hY0 s) (by positivity)
  have hTle : T * Tᴴ ≤ (d ^ s) • (1 : Matrix (A × B) (A × B) ℂ) := by
    rw [hTT]
    exact hconj.trans hRHS
  exact norm_bound T (d ^ s) (by positivity) hTle

theorem part72 (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensity ρ) (s : ℝ) (hs0 : 0 < s)
    (hs1 : s ≤ 1) :
    opNorm (gpow ((1 : Matrix A A ℂ) ⊗ₖ ptraceLeft ρ) (-s / 2) * gpow ρ (s / 2))
      ≤ (Fintype.card A : ℝ) ^ (s / 2) := by
  set Y := ((1 : Matrix A A ℂ) ⊗ₖ ptraceLeft ρ) with hYdef
  set d : ℝ := (Fintype.card A : ℝ) with hddef
  have hd : 0 < d := by
    rw [hddef]
    exact_mod_cast card_pos_of_density ρ hρ
  have hX0 := nonneg_of_density ρ hρ
  have hY0 : 0 ≤ Y := Y_nonneg ρ hρ
  have hXY : ρ ≤ d • Y := rho_le ρ hρ.1
  have hLH := loewner _ _ hXY s hs0.le hs1
  rw [smul_rpow' Y hY0 d hd.le s] at hLH
  set P := gpow Y (-s / 2) with hPdef
  have hPs : star P = P := gpow_herm Y (-s / 2)
  have hconj := star_left_conjugate_le_conjugate hLH P
  rw [hPs] at hconj
  set T := P * gpow ρ (s / 2) with hTdef
  have hTT : T * Tᴴ = P * ρ ^ s * P := by
    rw [hTdef, Matrix.conjTranspose_mul, gpow_herm, ← Matrix.star_eq_conjTranspose, hPs,
      Matrix.mul_assoc, ← Matrix.mul_assoc (gpow ρ (s / 2)), gpow_sq ρ hX0 s,
      gpow_eq_rpow ρ hX0 s hs0.ne', ← Matrix.mul_assoc]
  have hRHS : P * (d ^ s • Y ^ s) * P ≤ (d ^ s) • (1 : Matrix (A × B) (A × B) ℂ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← gpow_eq_rpow Y hY0 s hs0.ne']
    exact smul_le_smul_of_nonneg_left (proj_le Y hY0 s) (by positivity)
  have hTle : T * Tᴴ ≤ (d ^ s) • (1 : Matrix (A × B) (A × B) ℂ) := by
    rw [hTT]
    exact hconj.trans hRHS
  have hnb := norm_bound T (d ^ s) (by positivity) hTle
  unfold opNorm
  apply Real.iSup_le _ (by positivity)
  intro v
  have hv : nsq v.1 = 1 := by
    have := v.2
    unfold IsUnitVec at this
    rw [← nsq_eq_re, this, Complex.one_re]
  rw [nsq_eq_re]
  have h1 := hnb v.1
  rw [hv, mul_one] at h1
  calc Real.sqrt (nsq (T *ᵥ v.1)) ≤ Real.sqrt (d ^ s) := Real.sqrt_le_sqrt h1
    _ = d ^ (s / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd.le]
        ring_nf

end P72

section P73

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

lemma S1_bound (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensity ρ) :
    (gpow ρ 1 * gpow ρ 1 * (gpow ((1 : Matrix A A ℂ) ⊗ₖ ptraceLeft ρ) (-1 / 2) *
      gpow ((1 : Matrix A A ℂ) ⊗ₖ ptraceLeft ρ) (-1 / 2))).trace.re ≤ (Fintype.card A : ℝ) := by
  set Y := ((1 : Matrix A A ℂ) ⊗ₖ ptraceLeft ρ) with hYdef
  have hX0 := nonneg_of_density ρ hρ
  set T := gpow Y (-1 / 2) * gpow ρ (1 / 2) with hT
  set R := gpow ρ (1 / 2) with hR
  set Z := T * R with hZ
  have hZ' : Z = gpow Y (-1 / 2) * gpow ρ 1 := by
    rw [hZ, hT, Matrix.mul_assoc, hR, gpow_sq ρ hX0 1]
  have htr : (gpow ρ 1 * gpow ρ 1 * (gpow Y (-1 / 2) * gpow Y (-1 / 2))).trace = (Zᴴ * Z).trace := by
    rw [hZ', Matrix.conjTranspose_mul, gpow_herm, gpow_herm]
    rw [Matrix.mul_assoc (gpow ρ 1) (gpow ρ 1), Matrix.trace_mul_comm (gpow ρ 1)]
    simp only [Matrix.mul_assoc]
  rw [htr, frob_cols]
  have hcol : ∀ k, (fun i => Z i k) = T *ᵥ (fun l => R l k) := by
    intro k
    funext i
    simp only [hZ, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hv := vec72 ρ hρ 1 one_pos le_rfl
  simp only [Real.rpow_one] at hv
  have h1 : ∑ k, nsq (fun i => Z i k) ≤ ∑ k, (Fintype.card A : ℝ) * nsq (fun l => R l k) := by
    apply Finset.sum_le_sum
    intro k _
    rw [hcol k]
    exact hv _
  have h2 : ∑ k, nsq (fun l => R l k) = 1 := by
    rw [← frob_cols, hR, gpow_herm, gpow_sq ρ hX0 1, gpow_one ρ hρ.1.1, hρ.2, Complex.one_re]
  rw [← Finset.mul_sum, h2, mul_one] at h1
  exact h1


lemma term_bound (a b c s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : |s| ≤ 1)
    (hsupp : b = 0 → a * c = 0) :
    let g : ℝ → ℝ → ℝ := fun t x => if x = 0 then 0 else x ^ t
    (g (s / 2) a * g (1 / 2) a * g (1 / 2) a * g (s / 2) a * (g (-s / 2) b * g (-s / 2) b) * c -
      g (1 / 2) a * g (1 / 2) a * g (s / 2) a * g (-s / 2) b * c -
      g (s / 2) a * g (1 / 2) a * g (1 / 2) a * g (-s / 2) b * c +
      g (1 / 2) a * g (1 / 2) a * 1 * c) ≤
    s ^ 2 * (c * (a ^ 2 * g (-1) b) + c * (if a = 0 then 0 else b) -
      2 * (c * (if b = 0 then 0 else a))) := by
  intro g
  by_cases ha0 : a = 0
  · simp [g, ha0]
  by_cases hb0 : b = 0
  · have := hsupp hb0
    simp only [g, hb0, if_true, if_neg ha0, mul_zero, zero_mul, sub_zero, zero_sub, mul_one,
      add_zero, zero_add]
    have hr : a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) = a := by
      rw [← Real.rpow_add (lt_of_le_of_ne ha (Ne.symm ha0))]; norm_num
    rw [hr, this]
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  simp only [g, if_neg ha0, if_neg hb0, mul_one]
  set p := a ^ (s / 2) with hp
  set q := b ^ (-s / 2) with hq
  set r := a ^ (1 / 2 : ℝ) with hr
  have hr2 : r * r = a := by
    rw [hr, ← Real.rpow_add hap]; norm_num
  have hpq : p * q = (a / b) ^ (s / 2) := by
    have e : (-s / 2) = -(s / 2) := by ring
    rw [hp, hq, e, Real.rpow_neg hbp.le, Real.div_rpow hap.le hbp.le, div_eq_mul_inv]
    rfl
  have hg1 : b ^ (-1 : ℝ) = 1 / b := by
    rw [Real.rpow_neg_one, one_div]
  rw [hg1]
  have hexpr : p * r * r * p * (q * q) * c - r * r * p * q * c - p * r * r * q * c + r * r * c =
      c * a * ((a / b) ^ (s / 2) - 1) ^ 2 := by
    rw [← hpq, ← hr2]
    ring
  rw [hexpr]
  have hsb := scalar_bound (a / b) s (div_pos hap hbp) hs
  have hca : 0 ≤ c * a := mul_nonneg hc ha
  have h1 : c * a * ((a / b) ^ (s / 2) - 1) ^ 2 ≤ c * a * (s ^ 2 * (a / b + 1 / (a / b) - 2)) :=
    mul_le_mul_of_nonneg_left hsb hca
  have h2 : c * a * (s ^ 2 * (a / b + 1 / (a / b) - 2)) =
      s ^ 2 * (c * (a ^ 2 * (1 / b)) + c * b - 2 * (c * a)) := by
    field_simp
  linarith [h1, h2.le, h2.ge]

lemma pt1 (x y cc : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (if x = 0 then 0 else x ^ (1 : ℝ)) * (if x = 0 then 0 else x ^ (1 : ℝ)) *
      ((if y = 0 then 0 else y ^ (-1 / 2 : ℝ)) * (if y = 0 then 0 else y ^ (-1 / 2 : ℝ))) * cc =
    cc * (x ^ 2 * (if y = 0 then 0 else y ^ (-1 : ℝ))) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hy0 : y = 0
  · simp [hy0]
  have hyp : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
  simp only [if_neg hx0, if_neg hy0, Real.rpow_one]
  have : y ^ (-1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ) = y ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hyp]; norm_num
  rw [this]
  ring

set_option maxHeartbeats 1000000 in
theorem part73 (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensity ρ) (s : ℝ) (hs1 : -1 ≤ s)
    (hs2 : s ≤ 1) :
    frobNorm ((gpow ((1 : Matrix A A ℂ) ⊗ₖ ptraceLeft ρ) (-s / 2) * gpow ρ (s / 2) - 1) *
        gpow ρ (1 / 2)) ≤ Real.sqrt (2 * ((Fintype.card A : ℝ) - 1)) * |s| := by
  classical
  set Y := ((1 : Matrix A A ℂ) ⊗ₖ ptraceLeft ρ) with hYdef
  set d : ℝ := (Fintype.card A : ℝ) with hddef
  have hX0 := nonneg_of_density ρ hρ
  have hY0 : 0 ≤ Y := Y_nonneg ρ hρ
  have hXH : ρ.IsHermitian := hρ.1.1
  have hYpsd : Y.PosSemidef := by
    have := Matrix.le_iff.mp hY0
    rwa [sub_zero] at this
  have hYH : Y.IsHermitian := hYpsd.1
  have hs : |s| ≤ 1 := abs_le.mpr ⟨hs1, hs2⟩
  set g : ℝ → ℝ → ℝ := fun t x => if x = 0 then 0 else x ^ t with hg
  set P := gpow Y (-s / 2) with hP
  set Q := gpow ρ (s / 2) with hQ
  set R := gpow ρ (1 / 2) with hR
  have hPH : Pᴴ = P := gpow_herm _ _
  have hQH : Qᴴ = Q := gpow_herm _ _
  have hRH : Rᴴ = R := gpow_herm _ _
  have hM : ((P * Q - 1) * R)ᴴ * ((P * Q - 1) * R) =
      R * Q * P * P * Q * R - R * Q * P * R - R * P * Q * R + R * R := by
    rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_mul, conjTranspose_one, hPH, hQH, hRH]
    noncomm_ring
  have eQRRQ : Q * R * R * Q = cfc (fun x => g (s / 2) x * g (1 / 2) x * g (1 / 2) x *
      g (s / 2) x) ρ := by
    simp only [hQ, hR, gpow]
    rw [cfc_mul', cfc_mul', cfc_mul']
  have ePP : P * P = cfc (fun y => g (-s / 2) y * g (-s / 2) y) Y := by
    simp only [hP, gpow]
    rw [cfc_mul']
  have eRRQ : R * R * Q = cfc (fun x => g (1 / 2) x * g (1 / 2) x * g (s / 2) x) ρ := by
    simp only [hQ, hR, gpow]
    rw [cfc_mul', cfc_mul']
  have eQRR : Q * R * R = cfc (fun x => g (s / 2) x * g (1 / 2) x * g (1 / 2) x) ρ := by
    simp only [hQ, hR, gpow]
    rw [cfc_mul', cfc_mul']
  have eRR : R * R = cfc (fun x => g (1 / 2) x * g (1 / 2) x) ρ := by
    simp only [hR, gpow]
    rw [cfc_mul']
  have eP : P = cfc (g (-s / 2)) Y := rfl
  have e1 : (1 : Matrix (A × B) (A × B) ℂ) = cfc (fun _ => (1 : ℝ)) Y := (cfc_const_one ℝ Y).symm
  have c1 : (R * Q * P * P * Q * R).trace = (Q * R * R * Q * (P * P)).trace := by
    rw [show R * Q * P * P * Q * R = (R * Q * P * P) * (Q * R) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have c2 : (R * Q * P * R).trace = (R * R * Q * P).trace := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have c3 : (R * P * Q * R).trace = (Q * R * R * P).trace := by
    rw [show R * P * Q * R = (R * P) * (Q * R) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have c4 : (R * R).trace = (R * R * 1).trace := by rw [Matrix.mul_one]
  set a := hXH.eigenvalues with ha_def
  set b := hYH.eigenvalues with hb_def
  set c : (A × B) → (A × B) → ℝ := fun i j => ‖(star (hXH.eigenvectorUnitary : Matrix (A × B) (A × B) ℂ) *
    (hYH.eigenvectorUnitary : Matrix (A × B) (A × B) ℂ)) i j‖ ^ 2 with hc_def
  have hTr : (((P * Q - 1) * R)ᴴ * ((P * Q - 1) * R)).trace.re =
      ∑ i, ∑ j, (g (s / 2) (a i) * g (1 / 2) (a i) * g (1 / 2) (a i) * g (s / 2) (a i) *
        (g (-s / 2) (b j) * g (-s / 2) (b j)) * c i j -
        g (1 / 2) (a i) * g (1 / 2) (a i) * g (s / 2) (a i) * g (-s / 2) (b j) * c i j -
        g (s / 2) (a i) * g (1 / 2) (a i) * g (1 / 2) (a i) * g (-s / 2) (b j) * c i j +
        g (1 / 2) (a i) * g (1 / 2) (a i) * 1 * c i j) := by
    rw [hM, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, c1, c2, c3, c4, eQRRQ, ePP,
      eRRQ, eQRR, eRR, e1, eP, trace_cfc ρ Y hXH hYH, trace_cfc ρ Y hXH hYH,
      trace_cfc ρ Y hXH hYH, trace_cfc ρ Y hXH hYH]
    simp only [Complex.add_re, Complex.sub_re, Complex.re_sum, Complex.ofReal_re]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have ha0 : ∀ i, 0 ≤ a i := hρ.1.eigenvalues_nonneg
  have hb0 : ∀ j, 0 ≤ b j := hYpsd.eigenvalues_nonneg
  have hc0 : ∀ i j, 0 ≤ c i j := fun i j => by positivity
  have hsupp : ∀ i j, b j = 0 → a i * c i j = 0 := fun i j hb =>
    support0 ρ Y hXH hYH d (rho_le ρ hρ.1) ha0 j hb i
  have hterm := fun i j => term_bound (a i) (b j) (c i j) s (ha0 i) (hb0 j) (hc0 i j) hs
    (hsupp i j)
  have hsum1 : (((P * Q - 1) * R)ᴴ * ((P * Q - 1) * R)).trace.re ≤
      ∑ i, ∑ j, s ^ 2 * (c i j * (a i ^ 2 * g (-1) (b j)) + c i j * (if a i = 0 then 0 else b j) -
        2 * (c i j * (if b j = 0 then 0 else a i))) := by
    rw [hTr]
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
  have hcol : ∀ j, ∑ i, c i j = 1 := fun j => W_col ρ Y hXH hYH j
  have hrow : ∀ i, ∑ j, c i j = 1 := fun i => W_row ρ Y hXH hYH i
  have htrX : ∑ i, a i = 1 := by
    have := hXH.trace_eq_sum_eigenvalues
    rw [hρ.2] at this
    have h4 := congrArg Complex.re this
    simp only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] at h4
    exact h4.symm
  have htrY : ∑ j, b j = d := by
    have := hYH.trace_eq_sum_eigenvalues
    rw [trace_Y ρ hρ] at this
    have h4 := congrArg Complex.re this
    simp only [Complex.natCast_re, Complex.re_sum, Complex.ofReal_re] at h4
    exact h4.symm
  -- S1
  have hS1 : ∑ i, ∑ j, c i j * (a i ^ 2 * g (-1) (b j)) ≤ d := by
    have h := S1_bound ρ hρ
    have e1' : gpow ρ 1 * gpow ρ 1 = cfc (fun x => g 1 x * g 1 x) ρ := by
      simp only [gpow]
      rw [cfc_mul']
    have e2' : gpow Y (-1 / 2) * gpow Y (-1 / 2) = cfc (fun y => g (-1 / 2) y * g (-1 / 2) y) Y := by
      simp only [gpow]
      rw [cfc_mul']
    rw [e1', e2', trace_cfc ρ Y hXH hYH] at h
    simp only [Complex.re_sum, Complex.ofReal_re] at h
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    exact (pt1 (a i) (b j) (c i j) (ha0 i) (hb0 j)).symm
  -- S2
  have hS2 : ∑ i, ∑ j, c i j * (if a i = 0 then 0 else b j) ≤ d := by
    have h1 : ∑ i, ∑ j, c i j * (if a i = 0 then 0 else b j) ≤ ∑ i, ∑ j, c i j * b j := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (hc0 i j)
      split_ifs
      · exact hb0 j
      · exact le_rfl
    have h2 : ∑ i, ∑ j, c i j * b j = ∑ j, b j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Finset.sum_mul, hcol j, one_mul]
    linarith
  -- S3
  have hS3 : ∑ i, ∑ j, c i j * (if b j = 0 then 0 else a i) = 1 := by
    have h1 : ∑ i, ∑ j, c i j * (if b j = 0 then 0 else a i) = ∑ i, ∑ j, c i j * a i := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      split_ifs with hbj
      · have := hsupp i j hbj
        rw [mul_zero]
        linarith [this, mul_comm (a i) (c i j)]
      · rfl
    have h2 : ∑ i, ∑ j, c i j * a i = ∑ i, a i := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_mul, hrow i, one_mul]
    rw [h1, h2, htrX]
  have hsum2 : ∑ i, ∑ j, s ^ 2 * (c i j * (a i ^ 2 * g (-1) (b j)) +
      c i j * (if a i = 0 then 0 else b j) - 2 * (c i j * (if b j = 0 then 0 else a i))) =
      s ^ 2 * (∑ i, ∑ j, c i j * (a i ^ 2 * g (-1) (b j)) +
        ∑ i, ∑ j, c i j * (if a i = 0 then 0 else b j) -
        2 * ∑ i, ∑ j, c i j * (if b j = 0 then 0 else a i)) := by
    have e : ∀ i j, s ^ 2 * (c i j * (a i ^ 2 * g (-1) (b j)) +
        c i j * (if a i = 0 then 0 else b j) - 2 * (c i j * (if b j = 0 then 0 else a i))) =
        s ^ 2 * (c i j * (a i ^ 2 * g (-1) (b j))) + s ^ 2 * (c i j * (if a i = 0 then 0 else b j)) -
          s ^ 2 * 2 * (c i j * (if b j = 0 then 0 else a i)) := fun i j => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hfin : (((P * Q - 1) * R)ᴴ * ((P * Q - 1) * R)).trace.re ≤ (2 * (d - 1)) * s ^ 2 := by
    rw [hsum2, hS3] at hsum1
    have hs2' : 0 ≤ s ^ 2 := sq_nonneg s
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hS1 hS2) hs2']
  have hd1 : 1 ≤ d := by
    rw [hddef]
    exact_mod_cast card_pos_of_density ρ hρ
  unfold frobNorm
  calc Real.sqrt (((P * Q - 1) * R)ᴴ * ((P * Q - 1) * R)).trace.re
      ≤ Real.sqrt ((2 * (d - 1)) * s ^ 2) := Real.sqrt_le_sqrt hfin
    _ = Real.sqrt (2 * (d - 1)) * |s| := by
        rw [Real.sqrt_mul (by linarith), Real.sqrt_sq_eq_abs]

end P73

end L11
end QCapStrongConverse

open Matrix Filter
open scoped ComplexOrder Kronecker Topology
open QCapStrongConverse

/-- **Lemma 11 (Conditional matrix powers).** arXiv:2609.08998v1, Lemma 11, p. 14, Eqs. (72)–(73).
For any state `ρ_AB` (singular allowed): for `0 < s ≤ 1`,
`‖(I_A ⊗ ρ_B)^{−s/2} ρ_AB^{s/2}‖_∞ ≤ (dim A)^{s/2}` (72); and for `−1 ≤ s ≤ 1`,
`‖[(I_A ⊗ ρ_B)^{−s/2} ρ_AB^{s/2} − I] √ρ_AB‖₂ ≤ √(2(dim A − 1)) |s|` (73). Negative powers are
evaluated on the support and extended by zero (`gpow`). -/
theorem solution {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensity ρ) :
    (∀ s : ℝ, 0 < s → s ≤ 1 →
      opNorm (gpow ((1 : Matrix A A ℂ) ⊗ₖ ptraceLeft ρ) (-s / 2) * gpow ρ (s / 2))
        ≤ (Fintype.card A : ℝ) ^ (s / 2)) ∧
    (∀ s : ℝ, -1 ≤ s → s ≤ 1 →
      frobNorm ((gpow ((1 : Matrix A A ℂ) ⊗ₖ ptraceLeft ρ) (-s / 2) * gpow ρ (s / 2) - 1) *
          gpow ρ (1 / 2))
        ≤ Real.sqrt (2 * ((Fintype.card A : ℝ) - 1)) * |s|) :=
  ⟨fun s h1 h2 => QCapStrongConverse.L11.part72 ρ hρ s h1 h2,
    fun s h1 h2 => QCapStrongConverse.L11.part73 ρ hρ s h1 h2⟩
