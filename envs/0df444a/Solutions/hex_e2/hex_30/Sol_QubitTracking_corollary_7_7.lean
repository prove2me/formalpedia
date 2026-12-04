-- Prove2me | solution 1 for QubitTracking.corollary_7_7
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:25:14.882448+00:00
-- url     : https://prove2.me/submissions/f470d12d-0a8b-4b84-b723-e62c61bb18e5

import Definitions.hex_45.hex_4f.Def_QubitTracking_anchorVec
import Definitions.hex_a1.hex_24.Def_QubitTracking_rigidityIso
import Theorems.hex_fb.hex_08.Thm_QubitTracking_lemma_7_6

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

section blk
variable (nh ne ns : ℕ) (hd : nh + ne + ns = d)

end blk

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

lemma sgn_one : sgn (1 : ZMod 2) = -1 := by
  unfold sgn
  have : (1 : ZMod 2).val = 1 := rfl
  rw [this]; simp

lemma sgn_zero : sgn (0 : ZMod 2) = 1 := by
  unfold sgn
  have : (0 : ZMod 2).val = 0 := rfl
  rw [this]; simp

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [h11, sgn_zero, sgn_one]

lemma sum_zero_of_flip (f : Bits (Fin d) → ℂ) (e : Bits (Fin d)) (h : ∀ c, f (c + e) = - f c) :
    ∑ c, f c = 0 := by
  have h1 : ∑ c, f (c + e) = ∑ c, f c :=
    Fintype.sum_equiv (Equiv.addRight e) (fun c => f (c + e)) f (fun c => rfl)
  have h2 : ∑ c, f (c + e) = - ∑ c, f c := by simp [h]
  have : (2 : ℂ) * ∑ c, f c = 0 := by linear_combination (-1 : ℂ) * h1 + h2
  simpa using this

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

section
variable (nh ne ns : ℕ) (hd : nh + ne + ns = d) (hd' : ns + ne + nh = d)

end

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

lemma card_bits (n : ℕ) : (Fintype.card (Bits (Fin n)) : ℂ) = 2 ^ n := by
  simp [Fintype.card_fun, ZMod.card]

lemma zmod2_add_eq_zero (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  revert a b; decide

lemma char_sum (n : ℕ) (a : Bits (Fin n)) :
    ∑ p : Bits (Fin n), sgn (a ⬝ᵥ p) = if a = 0 then (2 : ℂ) ^ n else 0 := by
  classical
  by_cases ha : a = 0
  · subst ha; simp [sgn_zero, card_bits]
  · rw [if_neg ha]
    obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
      by_contra h; push Not at h; exact ha (funext h)
    have hk1 : a k = 1 := by rcases zmod2_cases (a k) with h | h; exact absurd h hk; exact h
    apply sum_zero_of_flip _ (Pi.single k 1)
    intro p
    rw [dotProduct_add, dotProduct_single, hk1, sgn_add]
    simp [sgn_one]

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.R

section norms
variable {ι : Type} [Fintype ι]

/-- the Euclidean norm of a vector -/
noncomputable def nrm (f : ι → ℂ) : ℝ := Real.sqrt (normSq f)

lemma nrm_eq (f : ι → ℂ) : nrm f = ‖(WithLp.toLp 2 f : EuclideanSpace ℂ ι)‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [nrm, normSq, Complex.sq_norm]

lemma star_dot_self (f : ι → ℂ) : star f ⬝ᵥ f = (normSq f : ℂ) := by
  simp only [dotProduct, normSq, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [mul_comm]; exact Complex.mul_conj _

end norms

end QubitTracking.Dev.R
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.R

open Dev.F45 (sgn_add sgn_one sgn_zero zmod2_cases sum_zero_of_flip char_sum card_bits zmod2_add_eq_zero)

lemma sigmaXZ_apply {n : ℕ} (a b y y' : Bits (Fin n)) :
    (sigmaX a * sigmaZ b) y y' = if y = y' + a then sgn (b ⬝ᵥ y') else 0 := by
  classical
  simp only [Matrix.mul_apply, sigmaX, sigmaZ]
  rw [Finset.sum_eq_single y']
  · by_cases h : y = y' + a <;> simp [h]
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma eq_add_iff {n : ℕ} (y y' a : Bits (Fin n)) : y = y' + a ↔ a = y + y' := by
  have h : ∀ p q r : ZMod 2, p = q + r ↔ r = p + q := by decide
  constructor
  · intro h1; funext i; exact (h _ _ _).1 (congrFun h1 i)
  · intro h1; funext i; exact (h _ _ _).2 (congrFun h1 i)

/-- the operator `S(y') = ∑_b (-1)^{b·y'} Z(b)` -/
noncomputable def Sm {n : ℕ} {β : Type} [Fintype β] (Z : Bits (Fin n) → Matrix β β ℂ)
    (y' : Bits (Fin n)) : Matrix β β ℂ :=
  ∑ b : Bits (Fin n), sgn (b ⬝ᵥ y') • Z b

/-- scalar of the rigidity isometry -/
noncomputable def cc (n : ℕ) : ℂ := ((2 : ℂ) ^ n)⁻¹ * ((Real.sqrt 2 : ℂ) ^ n)⁻¹

lemma Phi_apply {n : ℕ} {β : Type} [Fintype β] (X Z : Bits (Fin n) → Matrix β β ℂ)
    (h h0 : β) (y y' : Bits (Fin n)) :
    rigidityIso X Z ((h, y), y') h0 = cc n * (X (y + y') * Sm Z y') h h0 := by
  classical
  unfold rigidityIso cc Sm
  simp only [sigmaXZ_apply]
  rw [Finset.sum_comm]
  simp only [Matrix.mul_sum, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_smul, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_eq_single (y + y')]
  · rw [if_pos ((eq_add_iff y y' (y + y')).2 rfl)]; ring
  · intro a _ ha
    rw [if_neg (fun h' => ha ((eq_add_iff y y' a).1 h'))]; simp
  · intro h; exact absurd (Finset.mem_univ _) h


lemma star_sgn (z : ZMod 2) : star (sgn z) = sgn z := by
  rcases zmod2_cases z with rfl | rfl <;> simp [sgn_zero, sgn_one]

lemma add_eq_zero_iff' {n : ℕ} (b b' : Bits (Fin n)) : b + b' = 0 ↔ b = b' := by
  constructor
  · intro h; funext j; exact (zmod2_add_eq_zero _ _).1 (congrFun h j)
  · intro h; funext j; exact (zmod2_add_eq_zero _ _).2 (congrFun h j)

lemma SS {n : ℕ} {β : Type} [Fintype β] [DecidableEq β] (Z : Bits (Fin n) → Matrix β β ℂ)
    (hZ : ∀ a, IsObservable (Z a)) :
    ∑ y' : Bits (Fin n), (Sm Z y')ᴴ * Sm Z y' = (((2 : ℂ) ^ n * 2 ^ n)) • (1 : Matrix β β ℂ) := by
  classical
  have hS : ∀ y', (Sm Z y')ᴴ = Sm Z y' := by
    intro y'; unfold Sm; rw [conjTranspose_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [conjTranspose_smul, (hZ b).1, star_sgn]
  simp_rw [hS]
  have h1 : ∀ y' : Bits (Fin n), Sm Z y' * Sm Z y' = ∑ b : Bits (Fin n), ∑ b' : Bits (Fin n),
      sgn ((b + b') ⬝ᵥ y') • (Z b * Z b') := by
    intro y'
    unfold Sm
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ => ?_))
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_dotProduct, sgn_add]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ b : Bits (Fin n), ∑ y' : Bits (Fin n), ∑ b' : Bits (Fin n),
      sgn ((b + b') ⬝ᵥ y') • (Z b * Z b') = ((2 : ℂ) ^ n) • (1 : Matrix β β ℂ) := by
    intro b
    rw [Finset.sum_comm]
    have : ∀ b' : Bits (Fin n), ∑ y' : Bits (Fin n), sgn ((b + b') ⬝ᵥ y') • (Z b * Z b') =
        (if b + b' = 0 then (2 : ℂ) ^ n else 0) • (Z b * Z b') := by
      intro b'
      rw [← Finset.sum_smul, char_sum]
    simp_rw [this]
    rw [Finset.sum_eq_single b]
    · rw [if_pos ((add_eq_zero_iff' b b).2 rfl), (hZ b).2]
    · intro b' _ hb'
      rw [if_neg (fun h => hb' ((add_eq_zero_iff' b b').1 h).symm)]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h2]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, card_bits]


lemma sqrt2_sq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; simp

lemma star_cc_mul_cc (n : ℕ) : star (cc n) * cc n = ((2 : ℂ) ^ n * 2 ^ n * 2 ^ n)⁻¹ := by
  have hr0 : ((Real.sqrt 2 : ℂ)) ≠ 0 := by
    have : (Real.sqrt 2) ≠ 0 := by positivity
    exact_mod_cast this
  have hstar : star (cc n) = cc n := by
    unfold cc
    simp [Complex.star_def, map_mul, map_inv₀, map_pow]
  rw [hstar]
  unfold cc
  have : ((Real.sqrt 2 : ℂ) ^ n) ^ 2 = 2 ^ n := by rw [← pow_mul, mul_comm, pow_mul, sqrt2_sq]
  have h2 : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h3 : ((Real.sqrt 2 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ hr0
  field_simp
  rw [this]

theorem isometry_rigidityIso {n : ℕ} {β : Type} [Fintype β] [DecidableEq β]
    (X Z : Bits (Fin n) → Matrix β β ℂ) (hX : ∀ a, IsObservable (X a)) (hZ : ∀ a, IsObservable (Z a)) :
    IsIsometry (rigidityIso X Z) := by
  classical
  unfold IsIsometry
  have hXX : ∀ a, (X a)ᴴ * X a = 1 := by
    intro a; rw [(hX a).1]; exact (hX a).2
  ext h1 h2
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, conjTranspose_apply, Phi_apply]
  have key : ∀ y y' : Bits (Fin n), ∑ h : β, star (cc n * (X (y + y') * Sm Z y') h h1) *
      (cc n * (X (y + y') * Sm Z y') h h2) = (star (cc n) * cc n) * ((Sm Z y')ᴴ * Sm Z y') h1 h2 := by
    intro y y'
    have : ((X (y + y') * Sm Z y')ᴴ * (X (y + y') * Sm Z y')) = (Sm Z y')ᴴ * Sm Z y' := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (X (y + y'))ᴴ, hXX, Matrix.one_mul]
    rw [← this, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    simp [conjTranspose_apply, star_mul']
    ring
  have e : ∀ f : β → Bits (Fin n) → Bits (Fin n) → ℂ,
      ∑ h, ∑ y, ∑ y', f h y y' = ∑ y, ∑ y', ∑ h, f h y y' := by
    intro f
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun y _ => Finset.sum_comm)
  rw [e]
  simp_rw [key, ← Finset.mul_sum]
  have hg : ∑ y' : Bits (Fin n), ((Sm Z y')ᴴ * Sm Z y') h1 h2 =
      (((2 : ℂ) ^ n * 2 ^ n) • (1 : Matrix β β ℂ)) h1 h2 := by
    rw [← Matrix.sum_apply, SS Z hZ]
  rw [hg, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul, card_bits,
    star_cc_mul_cc]
  have h2n : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ two_ne_zero
  by_cases h : h1 = h2
  · subst h; simp; field_simp
  · simp [h]

end QubitTracking.Dev.R
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.R

open Dev.F45 (sgn_add sgn_one sgn_zero zmod2_cases sum_zero_of_flip char_sum card_bits zmod2_add_eq_zero)

variable {n : ℕ} {β : Type} [Fintype β] [DecidableEq β]

lemma actLeft_sigmaZ (a : Bits (Fin n)) (ψ : Bits (Fin n) × β → ℂ) (x : Bits (Fin n)) (h : β) :
    actLeft (sigmaZ a) ψ (x, h) = sgn (a ⬝ᵥ x) * ψ (x, h) := by
  classical
  unfold actLeft
  simp only [sigmaZ]
  rw [Finset.sum_eq_single x]
  · simp
  · intro x' _ hx'; simp [Ne.symm hx']
  · intro h'; exact absurd (Finset.mem_univ _) h'

lemma sgn_mul_self (z : ZMod 2) : sgn z * sgn z = 1 := by
  rcases zmod2_cases z with rfl | rfl <;> simp [sgn_zero, sgn_one]

end QubitTracking.Dev.R
end

section
/-! Corollary 7.7: EPR pair rigidity from two equality tests. -/

set_option autoImplicit false

open Matrix
open scoped Kronecker

namespace QubitTracking.Dev.Q713Rig

open QubitTracking.Dev.F45 QubitTracking.Dev.R

section general

variable {α α' β β' δ : Type} [Fintype α] [Fintype α'] [Fintype β] [Fintype β'] [Fintype δ]

lemma actLeft_actLeft (M : Matrix α' α ℂ) {α'' : Type} (N : Matrix α'' α' ℂ) (ψ : α × β → ℂ) :
    actLeft N (actLeft M ψ) = actLeft (N * M) ψ := by
  funext p
  simp only [actLeft, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma actRight_actRight (M : Matrix β' β ℂ) (N : Matrix δ β' ℂ) (ψ : α × β → ℂ) :
    actRight N (actRight M ψ) = actRight (N * M) ψ := by
  funext p
  simp only [actRight, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma actLeft_actRight (M : Matrix α' α ℂ) (N : Matrix β' β ℂ) (ψ : α × β → ℂ) :
    actLeft M (actRight N ψ) = actRight N (actLeft M ψ) := by
  funext p
  simp only [actLeft, actRight, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma normSq_iso [DecidableEq α] (V : Matrix β α ℂ) (hV : Vᴴ * V = 1) (f : α → ℂ) :
    normSq (V *ᵥ f) = normSq f := by
  have h1 : star (V *ᵥ f) ⬝ᵥ (V *ᵥ f) = star f ⬝ᵥ f := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hV, vecMul_one]
  rw [star_dot_self, star_dot_self] at h1
  exact_mod_cast h1

lemma normSq_actRight [DecidableEq β] (V : Matrix β' β ℂ) (hV : Vᴴ * V = 1) (ψ : α × β → ℂ) :
    normSq (actRight V ψ) = normSq ψ := by
  have h : ∀ {γ : Type} [Fintype γ] (χ : α × γ → ℂ),
      normSq χ = ∑ x, normSq (fun h => χ (x, h)) := by
    intro γ _ χ
    unfold normSq; rw [Fintype.sum_prod_type]
  rw [h (actRight V ψ), h ψ]
  exact Finset.sum_congr rfl fun x _ => normSq_iso V hV (fun h0 => ψ (x, h0))

lemma normSq_actLeft [DecidableEq α] (V : Matrix α' α ℂ) (hV : Vᴴ * V = 1) (ψ : α × β → ℂ) :
    normSq (actLeft V ψ) = normSq ψ := by
  have h : ∀ {γ : Type} [Fintype γ] (χ : γ × β → ℂ),
      normSq χ = ∑ y, normSq (fun a => χ (a, y)) := by
    intro γ _ χ
    unfold normSq; rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [h (actLeft V ψ), h ψ]
  exact Finset.sum_congr rfl fun y _ => normSq_iso V hV (fun a => ψ (a, y))

end general

variable {n : ℕ}

lemma sigmaZ_herm (a : Bits (Fin n)) : (sigmaZ a)ᴴ = sigmaZ a := by
  ext x y
  rw [conjTranspose_apply]
  unfold sigmaZ
  by_cases h : x = y
  · subst h; simp [star_sgn]
  · rw [if_neg h, if_neg (Ne.symm h), star_zero]

lemma sigmaZ_sq (a : Bits (Fin n)) : sigmaZ a * sigmaZ a = 1 := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · unfold sigmaZ
    rw [if_pos rfl, one_apply]
    split
    · rw [sgn_mul_self]
    · rw [mul_zero]
  · intro z _ hz
    unfold sigmaZ
    rw [if_neg (Ne.symm hz), zero_mul]
  · simp

section obs

variable {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

noncomputable def Dz (γ : Type) [DecidableEq γ] (a : Bits (Fin n)) :
    Matrix (Bits (Fin n) × γ) (Bits (Fin n) × γ) ℂ :=
  sigmaZ a ⊗ₖ (1 : Matrix γ γ ℂ)

noncomputable def Wo (V : Matrix (Bits (Fin n) × γ) β ℂ) (a : Bits (Fin n)) : Matrix β β ℂ :=
  Vᴴ * Dz γ a * V

lemma Wo_obs (V : Matrix (Bits (Fin n) × γ) β ℂ) (h1 : Vᴴ * V = 1) (h2 : V * Vᴴ = 1)
    (a : Bits (Fin n)) : IsObservable (Wo V a) := by
  have hD : (Dz γ a)ᴴ = Dz γ a := by
    unfold Dz; rw [conjTranspose_kronecker, sigmaZ_herm, conjTranspose_one]
  have hD2 : Dz γ a * Dz γ a = 1 := by
    unfold Dz; rw [← mul_kronecker_mul, sigmaZ_sq, Matrix.one_mul, one_kronecker_one]
  constructor
  · unfold Wo
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hD, Matrix.mul_assoc]
  · unfold Wo
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V Vᴴ, h2, Matrix.one_mul, ← Matrix.mul_assoc (Dz γ a), hD2,
      Matrix.one_mul, h1]

lemma Dz_act (a : Bits (Fin n)) (χ : Bits (Fin n) × (Bits (Fin n) × γ) → ℂ)
    (x y : Bits (Fin n)) (g : γ) :
    actRight (Dz γ a) χ (x, (y, g)) = sgn (a ⬝ᵥ y) * χ (x, (y, g)) := by
  unfold actRight Dz
  simp only
  rw [Finset.sum_eq_single (y, g)]
  · simp [kroneckerMap_apply, sigmaZ]
  · rintro ⟨y', g'⟩ _ h
    rw [kroneckerMap_apply]
    by_cases hy : y = y'
    · subst hy
      have : g ≠ g' := fun hg => h (by rw [hg])
      rw [one_apply_ne this, mul_zero, zero_mul]
    · simp [sigmaZ, hy]
  · simp

lemma sgn_diff (z w : ZMod 2) : Complex.normSq (sgn z - sgn w) = 2 - 2 * (sgn (z + w)).re := by
  rcases zmod2_cases z with rfl | rfl <;> rcases zmod2_cases w with rfl | rfl <;>
    · have h11 : (1 : ZMod 2) + 1 = 0 := rfl
      simp [h11, sgn_zero, sgn_one, Complex.normSq_apply]
      try norm_num

lemma sum_sgn_diff (x y : Bits (Fin n)) :
    ∑ a : Bits (Fin n), Complex.normSq (sgn (a ⬝ᵥ x) - sgn (a ⬝ᵥ y))
      = if x = y then 0 else 2 * 2 ^ n := by
  have h1 : ∀ a : Bits (Fin n), Complex.normSq (sgn (a ⬝ᵥ x) - sgn (a ⬝ᵥ y))
      = 2 - 2 * (sgn ((x + y) ⬝ᵥ a)).re := by
    intro a
    rw [sgn_diff, dotProduct_comm (x + y), dotProduct_add]
  simp only [h1]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.re_sum, char_sum]
  have h2 : (x + y = 0) ↔ x = y := by
    constructor
    · intro h; funext i
      exact (zmod2_add_eq_zero _ _).1 (congrFun h i)
    · intro h; subst h; funext i
      exact (zmod2_add_eq_zero _ _).2 rfl
  have h3 : (Fintype.card (Bits (Fin n)) : ℝ) = 2 ^ n := by
    simp [ZMod.card]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h3]
  by_cases h : x = y
  · rw [if_pos (h2.2 h), if_pos h]
    have : ((2 : ℂ) ^ n).re = 2 ^ n := by
      rw [show ((2 : ℂ) ^ n) = (((2:ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    rw [this]; ring
  · rw [if_neg (fun h' => h (h2.1 h')), if_neg h, Complex.zero_re]
    ring

lemma err_bound (V : Matrix (Bits (Fin n) × γ) β ℂ) (h1 : Vᴴ * V = 1) (h2 : V * Vᴴ = 1)
    (φ : Bits (Fin n) × β → ℂ) (hφ : normSq φ = 1) (ε : ℝ)
    (h : 1 - ε ≤ eqOverlap (actRight V φ)) :
    0 ≤ ε ∧ avg (fun a : Bits (Fin n) =>
      normSq (fun p => actLeft (sigmaZ a) φ p - actRight (Wo V a) φ p)) ≤ 2 * ε := by
  classical
  set χ := actRight V φ with hχ
  have hχ1 : normSq χ = 1 := by rw [hχ, normSq_actRight V h1, hφ]
  have hsplit : ∑ x, ∑ y, ∑ g, Complex.normSq (χ (x, (y, g))) = 1 := by
    rw [← hχ1]
    unfold normSq
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => (Fintype.sum_prod_type
      (fun q : Bits (Fin n) × γ => Complex.normSq (χ (x, q)))).symm
  have hoff : ∑ x, ∑ y, (if x = y then 0 else ∑ g, Complex.normSq (χ (x, (y, g))))
      = 1 - eqOverlap χ := by
    rw [← hsplit]
    unfold eqOverlap
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : ∀ y, (if x = y then 0 else ∑ g, Complex.normSq (χ (x, (y, g))))
        = (∑ g, Complex.normSq (χ (x, (y, g))))
          - (if x = y then ∑ g, Complex.normSq (χ (x, (y, g))) else 0) := by
      intro y; split <;> simp
    simp only [this]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp
  have hoff0 : 0 ≤ 1 - eqOverlap χ := by
    rw [← hoff]
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    split
    · exact le_rfl
    · exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  refine ⟨by linarith, ?_⟩
  have herr : ∀ a : Bits (Fin n),
      normSq (fun p => actLeft (sigmaZ a) φ p - actRight (Wo V a) φ p)
        = ∑ x, ∑ y, Complex.normSq (sgn (a ⬝ᵥ x) - sgn (a ⬝ᵥ y))
            * ∑ g, Complex.normSq (χ (x, (y, g))) := by
    intro a
    rw [← normSq_actRight V h1]
    have e : actRight V (fun p => actLeft (sigmaZ a) φ p - actRight (Wo V a) φ p)
        = fun p => actLeft (sigmaZ a) χ p - actRight (Dz γ a) χ p := by
      have e1 : actRight V (fun p => actLeft (sigmaZ a) φ p - actRight (Wo V a) φ p)
          = fun p => actRight V (actLeft (sigmaZ a) φ) p
              - actRight V (actRight (Wo V a) φ) p := by
        funext p
        simp only [actRight, mul_sub, Finset.sum_sub_distrib]
      have e2 : V * Wo V a = Dz γ a * V := by
        unfold Wo
        simp only [← Matrix.mul_assoc]
        rw [h2, Matrix.one_mul]
      rw [e1, actRight_actRight, e2, ← actRight_actRight, ← actLeft_actRight]
    rw [e]
    unfold normSq
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    dsimp only
    rw [actLeft_sigmaZ, Dz_act, ← sub_mul, Complex.normSq_mul]
  have htot : ∑ a : Bits (Fin n),
      normSq (fun p => actLeft (sigmaZ a) φ p - actRight (Wo V a) φ p)
        = 2 * 2 ^ n * (1 - eqOverlap χ) := by
    simp only [herr]
    rw [← hoff, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, sum_sgn_diff]
    split <;> ring
  unfold avg
  have h3 : (Fintype.card (Bits (Fin n)) : ℝ) = 2 ^ n := by
    simp [ZMod.card]
  rw [htot, h3]
  have : ((2:ℝ) ^ n)⁻¹ * (2 * 2 ^ n * (1 - eqOverlap χ)) = 2 * (1 - eqOverlap χ) := by
    field_simp
  rw [this]
  linarith

end obs

/-! ### Hadamard -/

lemma had_iso : (hadamard (Fin n))ᴴ * hadamard (Fin n) = 1 := by
  ext x y
  rw [Matrix.mul_apply]
  have hc : star (((Real.sqrt 2 : ℂ) ^ n)⁻¹) * ((Real.sqrt 2 : ℂ) ^ n)⁻¹ = ((2:ℂ) ^ n)⁻¹ := by
    have : star (((Real.sqrt 2 : ℂ) ^ n)⁻¹) = ((Real.sqrt 2 : ℂ) ^ n)⁻¹ := by
      simp [Complex.conj_ofReal]
    rw [this, ← mul_inv, ← mul_pow, ← sq, sqrt2_sq]
  have : ∀ z : Bits (Fin n), (hadamard (Fin n))ᴴ x z * hadamard (Fin n) z y
      = ((2:ℂ) ^ n)⁻¹ * sgn ((x + y) ⬝ᵥ z) := by
    intro z
    rw [conjTranspose_apply]
    unfold hadamard
    rw [Fintype.card_fin, star_mul', star_sgn, add_dotProduct, sgn_add, dotProduct_comm z x,
      dotProduct_comm z y, ← hc]
    ring
  simp only [this]
  rw [← Finset.mul_sum, char_sum, one_apply]
  have h2 : (x + y = 0) ↔ x = y := by
    constructor
    · intro h; funext i
      exact (zmod2_add_eq_zero _ _).1 (congrFun h i)
    · intro h; subst h; funext i
      exact (zmod2_add_eq_zero _ _).2 rfl
  by_cases h : x = y
  · rw [if_pos (h2.2 h), if_pos h, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)]
  · rw [if_neg (fun h' => h (h2.1 h')), if_neg h, mul_zero]

lemma had_sigma (a : Bits (Fin n)) :
    hadamard (Fin n) * sigmaX a = sigmaZ a * hadamard (Fin n) := by
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (y + a),
    Finset.sum_eq_single x]
  · unfold sigmaX sigmaZ hadamard
    rw [if_pos rfl, if_pos rfl, dotProduct_add, sgn_add, dotProduct_comm x a]
    ring
  · intro z _ hz
    unfold sigmaZ
    rw [if_neg (Ne.symm hz), zero_mul]
  · simp
  · intro z _ hz
    unfold sigmaX
    rw [if_neg hz, mul_zero]
  · simp

/-! ### the main statement for a unitary dilation -/

lemma dilated (C0 : ℝ) (hC0 : 0 < C0)
    (h76 : ∀ (n : ℕ) (β : Type) [Fintype β] [DecidableEq β] (ψ : Bits (Fin n) × β → ℂ),
        normSq ψ = 1 →
        ∀ (X Z : Bits (Fin n) → Matrix β β ℂ), (∀ a, IsObservable (X a)) → (∀ a, IsObservable (Z a)) →
        ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
          avg (fun a : Bits (Fin n) =>
            normSq (fun p => actLeft (sigmaX a) ψ p - actRight (X a) ψ p)) ≤ ε →
          avg (fun a : Bits (Fin n) =>
            normSq (fun p => actLeft (sigmaZ a) ψ p - actRight (Z a) ψ p)) ≤ ε →
          IsIsometry (rigidityIso X Z) ∧
            1 - C0 * Real.sqrt ε ≤ eprOverlap (actRight (rigidityIso X Z) ψ))
    {β γ β' : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype β'] [DecidableEq β']
    (ψ : Bits (Fin n) × β → ℂ) (hψ : normSq ψ = 1)
    (UX UZ : Matrix (Bits (Fin n) × γ) β ℂ) (ε : ℝ)
    (hZ : 1 - ε ≤ eqOverlap (actRight UZ ψ))
    (hX : 1 - ε ≤ eqOverlap (actLeft (hadamard (Fin n)) (actRight UX ψ)))
    (J : Matrix β' β ℂ) (hJ : Jᴴ * J = 1)
    (VX VZ : Matrix (Bits (Fin n) × γ) β' ℂ)
    (x1 : VXᴴ * VX = 1) (x2 : VX * VXᴴ = 1) (z1 : VZᴴ * VZ = 1) (z2 : VZ * VZᴴ = 1)
    (hVX : VX * J = UX) (hVZ : VZ * J = UZ) :
    IsIsometry (rigidityIso (Wo VX) (Wo VZ) * J) ∧
      1 - (2 * C0 + 2) * Real.sqrt ε
        ≤ eprOverlap (actRight (rigidityIso (Wo VX) (Wo VZ) * J) ψ) := by
  have hXo : ∀ a, IsObservable (Wo VX a) := fun a => Wo_obs VX x1 x2 a
  have hZo : ∀ a, IsObservable (Wo VZ a) := fun a => Wo_obs VZ z1 z2 a
  have hiso : (rigidityIso (Wo VX) (Wo VZ))ᴴ * rigidityIso (Wo VX) (Wo VZ) = 1 :=
    isometry_rigidityIso _ _ hXo hZo
  refine ⟨?_, ?_⟩
  · unfold IsIsometry
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rigidityIso (Wo VX) (Wo VZ))ᴴ,
      hiso, Matrix.one_mul, hJ]
  set φ := actRight J ψ with hφ
  clear_value φ
  have hφ1 : normSq φ = 1 := by rw [hφ, normSq_actRight J hJ, hψ]
  have ez : actRight VZ φ = actRight UZ ψ := by rw [hφ, actRight_actRight, hVZ]
  have ex : actRight VX (actLeft (hadamard (Fin n)) φ)
      = actLeft (hadamard (Fin n)) (actRight UX ψ) := by
    rw [← actLeft_actRight, hφ, actRight_actRight, hVX]
  have hZe := err_bound VZ z1 z2 φ hφ1 ε (by rw [ez]; exact hZ)
  have hXe := err_bound VX x1 x2 (actLeft (hadamard (Fin n)) φ)
    (by rw [normSq_actLeft _ had_iso, hφ1]) ε (by rw [ex]; exact hX)
  have hXe' : avg (fun a : Bits (Fin n) =>
      normSq (fun p => actLeft (sigmaX a) φ p - actRight (Wo VX a) φ p)) ≤ 2 * ε := by
    have : ∀ a : Bits (Fin n),
        normSq (fun p => actLeft (sigmaX a) φ p - actRight (Wo VX a) φ p)
          = normSq (fun p => actLeft (sigmaZ a) (actLeft (hadamard (Fin n)) φ) p
              - actRight (Wo VX a) (actLeft (hadamard (Fin n)) φ) p) := by
      intro a
      rw [← normSq_actLeft _ had_iso]
      have e : actLeft (hadamard (Fin n))
            (fun p => actLeft (sigmaX a) φ p - actRight (Wo VX a) φ p)
          = fun p => actLeft (hadamard (Fin n)) (actLeft (sigmaX a) φ) p
              - actLeft (hadamard (Fin n)) (actRight (Wo VX a) φ) p := by
        funext p
        simp only [actLeft, mul_sub, Finset.sum_sub_distrib]
      rw [e, actLeft_actLeft, had_sigma, ← actLeft_actLeft, actLeft_actRight]
    simp only [this]
    exact hXe.2
  have hε := hZe.1
  have hΦ : actRight (rigidityIso (Wo VX) (Wo VZ) * J) ψ
      = actRight (rigidityIso (Wo VX) (Wo VZ)) φ := by
    rw [hφ, actRight_actRight]
  rw [hΦ]
  have hs := Real.sqrt_nonneg ε
  by_cases h : 2 * ε ≤ 1
  · have := (h76 n β' φ hφ1 _ _ hXo hZo (2 * ε) (by linarith) h hXe' hZe.2).2
    refine le_trans ?_ this
    have h2 : Real.sqrt (2 * ε) ≤ 2 * Real.sqrt ε := by
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have : Real.sqrt (2 * ε) ≤ Real.sqrt (4 * ε) := Real.sqrt_le_sqrt (by linarith)
      rwa [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), h4] at this
    have h3 := mul_le_mul_of_nonneg_left h2 hC0.le
    nlinarith
  · have h2 : (1:ℝ) / 2 ≤ Real.sqrt ε := by
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith
    have h3 : 0 ≤ eprOverlap (actRight (rigidityIso (Wo VX) (Wo VZ)) φ) :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    nlinarith [mul_nonneg hC0.le hs]

/-! ### completing the partial isometry -/

lemma exists_unitary {β K : Type} [Fintype β] [DecidableEq β] [Fintype K] [DecidableEq K]
    (A B : Matrix K β ℂ) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    ∃ R : Matrix K K ℂ, Rᴴ * R = 1 ∧ R * Rᴴ = 1 ∧ R * A = B := by
  have mk : ∀ M : Matrix K β ℂ, Mᴴ * M = 1 →
      ∃ f : EuclideanSpace ℂ β →ₗᵢ[ℂ] EuclideanSpace ℂ K,
        ∀ x, f x = WithLp.toLp 2 (M *ᵥ x.ofLp) := by
    intro M hM
    refine ⟨⟨Matrix.toEuclideanLin M, fun x => ?_⟩, fun x => rfl⟩
    show ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ = ‖x‖
    rw [← nrm_eq]
    unfold nrm
    rw [normSq_iso M hM]
    exact nrm_eq x.ofLp
  obtain ⟨fa, hfa⟩ := mk A hA
  obtain ⟨fb, hfb⟩ := mk B hB
  let L : LinearMap.range fa.toLinearMap →ₗᵢ[ℂ] EuclideanSpace ℂ K :=
    fb.comp fa.equivRange.symm.toLinearIsometry
  let T := L.extend
  have hT : ∀ x, T (fa x) = fb x := by
    intro x
    have h1 : T (fa x) = L (fa.equivRange x) := L.extend_apply (fa.equivRange x)
    rw [h1]
    show fb (fa.equivRange.symm (fa.equivRange x)) = fb x
    rw [LinearIsometryEquiv.symm_apply_apply]
  let R : Matrix K K ℂ := fun i j => T (EuclideanSpace.single j 1) i
  have hR : ∀ v : K → ℂ, R *ᵥ v = (T (WithLp.toLp 2 v)).ofLp := by
    intro v
    have e : (WithLp.toLp 2 v : EuclideanSpace ℂ K)
        = ∑ j, v j • EuclideanSpace.single j (1:ℂ) := by
      ext i
      simp [Pi.single_apply]
    funext i
    rw [e, map_sum]
    simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, mulVec, dotProduct, R]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h1 : Rᴴ * R = 1 := by
    ext i j
    have h := T.inner_map_map (EuclideanSpace.single i (1:ℂ)) (EuclideanSpace.single j 1)
    rw [EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.inner_apply] at h
    simp only [RCLike.inner_apply, PiLp.single_apply] at h
    rw [Matrix.mul_apply, one_apply]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h
    rw [conjTranspose_apply, mul_comm]
    rfl
  refine ⟨R, h1, mul_eq_one_comm.1 h1, ?_⟩
  ext i j
  have h2 : R *ᵥ (fun k => A k j) = fun k => B k j := by
    rw [hR]
    have ea : (WithLp.toLp 2 (fun k => A k j) : EuclideanSpace ℂ K)
        = fa (EuclideanSpace.single j 1) := by
      rw [hfa, PiLp.ofLp_single, mulVec_single_one]; rfl
    rw [ea, hT, hfb, PiLp.ofLp_single, mulVec_single_one]; rfl
  exact congrFun h2 i

end QubitTracking.Dev.Q713Rig

namespace QubitTracking

theorem chk_corollary_7_7 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (β γ : Type) [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
        (ψ : Bits (Fin n) × β → ℂ), normSq ψ = 1 →
        ∀ (UX UZ : Matrix (Bits (Fin n) × γ) β ℂ), IsIsometry UX → IsIsometry UZ →
        ∀ ε : ℝ,
          1 - ε ≤ eqOverlap (actRight UZ ψ) →
          1 - ε ≤ eqOverlap (actLeft (hadamard (Fin n)) (actRight UX ψ)) →
          (∃ (H' : Type) (_ : Fintype H') (_ : DecidableEq H')
              (Φ : Matrix (H' × Bits (Fin n)) β ℂ),
            IsIsometry Φ ∧ 1 - C * Real.sqrt ε ≤ eprOverlap (actRight Φ ψ)) ∧
          ∀ (α : Type) [Fintype α] [DecidableEq α] (α₀ : α)
            (VX VZ : Matrix (Bits (Fin n) × γ) (β × α) ℂ),
            VXᴴ * VX = 1 → VX * VXᴴ = 1 → VZᴴ * VZ = 1 → VZ * VZᴴ = 1 →
            (∀ g h, VX g (h, α₀) = UX g h) → (∀ g h, VZ g (h, α₀) = UZ g h) →
            let Wop : Matrix (Bits (Fin n) × γ) (β × α) ℂ → Bits (Fin n) → Matrix (β × α) (β × α) ℂ :=
              fun V a => Vᴴ * kroneckerMap (· * ·) (sigmaZ a) (1 : Matrix γ γ ℂ) * V
            let Φ : Matrix (((β × α) × Bits (Fin n)) × Bits (Fin n)) β ℂ :=
              rigidityIso (Wop VX) (Wop VZ) *
                (Matrix.of fun (p : β × α) (h : β) => if p.1 = h ∧ p.2 = α₀ then (1 : ℂ) else 0)
            IsIsometry Φ ∧ 1 - C * Real.sqrt ε ≤ eprOverlap (actRight Φ ψ) := by
  obtain ⟨C0, hC0, h76⟩ := lemma_7_6
  refine ⟨2 * C0 + 2, by linarith, ?_⟩
  intro n β γ _ _ _ _ ψ hψ UX UZ hUX hUZ ε hZ hX
  refine ⟨?_, ?_⟩
  · obtain ⟨R, r1, r2, r3⟩ := Dev.Q713Rig.exists_unitary UZ UX hUZ hUX
    have h1 : (1 : Matrix (Bits (Fin n) × γ) (Bits (Fin n) × γ) ℂ)ᴴ * 1 = 1 := by
      rw [conjTranspose_one, Matrix.one_mul]
    have h2 : (1 : Matrix (Bits (Fin n) × γ) (Bits (Fin n) × γ) ℂ) * 1ᴴ = 1 := by
      rw [conjTranspose_one, Matrix.one_mul]
    have h := Dev.Q713Rig.dilated C0 hC0 h76 ψ hψ UX UZ ε hZ hX UZ hUZ R 1 r1 r2 h1 h2 r3
      (Matrix.one_mul _)
    exact ⟨_, inferInstance, inferInstance, _, h⟩
  · intro α _ _ α₀ VX VZ x1 x2 z1 z2 hx hz Wop Φ
    set J : Matrix (β × α) β ℂ :=
      Matrix.of fun (p : β × α) (h : β) => if p.1 = h ∧ p.2 = α₀ then (1 : ℂ) else 0 with hJdef
    have hmul : ∀ (V : Matrix (Bits (Fin n) × γ) (β × α) ℂ) (U : Matrix (Bits (Fin n) × γ) β ℂ),
        (∀ g h, V g (h, α₀) = U g h) → V * J = U := by
      intro V U hV
      ext g h
      rw [Matrix.mul_apply, Finset.sum_eq_single (h, α₀)]
      · simp [J, hV]
      · rintro ⟨h', a'⟩ _ hne
        have : ¬ (h' = h ∧ a' = α₀) := fun hc => hne (by rw [hc.1, hc.2])
        simp only [J, of_apply, if_neg this, mul_zero]
      · simp
    have hJ : Jᴴ * J = 1 := by
      ext h h'
      rw [Matrix.mul_apply, Finset.sum_eq_single (h, α₀)]
      · rw [conjTranspose_apply, one_apply]
        simp [J]
      · rintro ⟨h'', a'⟩ _ hne
        have : ¬ (h'' = h ∧ a' = α₀) := fun hc => hne (by rw [hc.1, hc.2])
        rw [conjTranspose_apply]
        simp only [J, of_apply, if_neg this, star_zero, zero_mul]
      · simp
    exact Dev.Q713Rig.dilated C0 hC0 h76 ψ hψ UX UZ ε hZ hX J hJ VX VZ x1 x2 z1 z2
      (hmul VX UX hx) (hmul VZ UZ hz)

end QubitTracking
end

theorem solution : type_of% @QubitTracking.chk_corollary_7_7 := @QubitTracking.chk_corollary_7_7
