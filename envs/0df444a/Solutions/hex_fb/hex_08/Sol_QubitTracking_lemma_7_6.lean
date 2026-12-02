-- Prove2me | solution 1 for QubitTracking.lemma_7_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:25:37.989601+00:00
-- url     : https://prove2.me/submissions/755ffe3a-5a1f-45b7-a66e-106aca3bd3db

import Definitions.hex_a1.hex_24.Def_QubitTracking_rigidityIso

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

lemma normSq_nonneg (f : ι → ℂ) : 0 ≤ normSq f :=
  Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

lemma nrm_sq (f : ι → ℂ) : (nrm f) ^ 2 = normSq f := Real.sq_sqrt (normSq_nonneg f)

lemma nrm_nonneg (f : ι → ℂ) : 0 ≤ nrm f := Real.sqrt_nonneg _

lemma nrm_eq (f : ι → ℂ) : nrm f = ‖(WithLp.toLp 2 f : EuclideanSpace ℂ ι)‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [nrm, normSq, Complex.sq_norm]

lemma nrm_add_le (f g : ι → ℂ) : nrm (f + g) ≤ nrm f + nrm g := by
  rw [nrm_eq, nrm_eq, nrm_eq]
  exact norm_add_le (WithLp.toLp 2 f : EuclideanSpace ℂ ι) (WithLp.toLp 2 g)

lemma nrm_zero : nrm (0 : ι → ℂ) = 0 := by
  simp [nrm, normSq]

lemma nrm_sum_le {κ : Type} (s : Finset κ) (f : κ → ι → ℂ) :
    nrm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nrm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nrm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nrm_add_le _ _).trans (by linarith)

lemma normSq_smul (c : ℂ) (f : ι → ℂ) : normSq (c • f) = Complex.normSq c * normSq f := by
  simp [normSq, Finset.mul_sum, map_mul]

lemma nrm_smul (c : ℂ) (f : ι → ℂ) : nrm (c • f) = ‖c‖ * nrm f := by
  unfold nrm
  rw [normSq_smul, Real.sqrt_mul (Complex.normSq_nonneg _)]
  congr 1

lemma sq_nrm_sum_le {κ : Type} (s : Finset κ) (f : κ → ι → ℂ) :
    (nrm (∑ i ∈ s, f i)) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (nrm (f i)) ^ 2 := by
  have h1 := nrm_sum_le s f
  have h2 : (nrm (∑ i ∈ s, f i)) ^ 2 ≤ (∑ i ∈ s, nrm (f i)) ^ 2 :=
    pow_le_pow_left₀ (nrm_nonneg _) h1 2
  exact h2.trans sq_sum_le_card_mul_sum_sq

lemma star_dot_self (f : ι → ℂ) : star f ⬝ᵥ f = (normSq f : ℂ) := by
  simp only [dotProduct, normSq, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [mul_comm]; exact Complex.mul_conj _

lemma normSq_mulVec {β : Type} [Fintype β] [DecidableEq β] (M : Matrix β β ℂ) (h : Mᴴ * M = 1)
    (u : β → ℂ) : normSq (M *ᵥ u) = normSq u := by
  have h1 : star (M *ᵥ u) ⬝ᵥ (M *ᵥ u) = star u ⬝ᵥ u := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  rw [star_dot_self, star_dot_self] at h1
  exact_mod_cast h1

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

/-- the vector whose squared norm is the EPR overlap -/
noncomputable def Vf (χ : Bits (Fin n) × ((β × Bits (Fin n)) × Bits (Fin n)) → ℂ) :
    Bits (Fin n) × β → ℂ :=
  fun p => ∑ x : Bits (Fin n), ((Real.sqrt 2 : ℂ) ^ n)⁻¹ * χ (x, ((p.2, p.1), x))

lemma eprOverlap_eq (χ : Bits (Fin n) × ((β × Bits (Fin n)) × Bits (Fin n)) → ℂ) :
    eprOverlap χ = normSq (Vf χ) := by
  unfold eprOverlap normSq Vf
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]

lemma actLeft_sigmaX (a : Bits (Fin n)) (ψ : Bits (Fin n) × β → ℂ) (x : Bits (Fin n)) (h : β) :
    actLeft (sigmaX a) ψ (x, h) = ψ (x + a, h) := by
  classical
  unfold actLeft
  simp only [sigmaX]
  rw [Finset.sum_eq_single (x + a)]
  · have : x = x + a + a := by
      funext i
      have : ∀ p q : ZMod 2, p = p + q + q := by decide
      exact this _ _
    simp [← this]
  · intro x' _ hx'
    have : ¬ (x = x' + a) := by
      intro h'; apply hx'
      rw [h']
      funext i
      have : ∀ p q : ZMod 2, p = p + q + q := by decide
      exact this _ _
    simp [this]
  · intro h'; exact absurd (Finset.mem_univ _) h'

lemma actLeft_sigmaZ (a : Bits (Fin n)) (ψ : Bits (Fin n) × β → ℂ) (x : Bits (Fin n)) (h : β) :
    actLeft (sigmaZ a) ψ (x, h) = sgn (a ⬝ᵥ x) * ψ (x, h) := by
  classical
  unfold actLeft
  simp only [sigmaZ]
  rw [Finset.sum_eq_single x]
  · simp
  · intro x' _ hx'; simp [Ne.symm hx']
  · intro h'; exact absurd (Finset.mem_univ _) h'

lemma actRight_apply {α β' : Type} [Fintype β] (M : Matrix β' β ℂ) (ψ : α × β → ℂ) (x : α) (h : β') :
    actRight M ψ (x, h) = (M *ᵥ (fun h0 => ψ (x, h0))) h := rfl

/-- `X(a) ψ_x − ψ_{x+a}` -/
noncomputable def eX (X : Bits (Fin n) → Matrix β β ℂ) (ψ : Bits (Fin n) × β → ℂ)
    (a x : Bits (Fin n)) : β → ℂ :=
  fun h => (X a *ᵥ (fun h0 => ψ (x, h0))) h - ψ (x + a, h)

/-- `Z(b) ψ_x − (-1)^{b·x} ψ_x` -/
noncomputable def eZ (Z : Bits (Fin n) → Matrix β β ℂ) (ψ : Bits (Fin n) × β → ℂ)
    (b x : Bits (Fin n)) : β → ℂ :=
  fun h => (Z b *ᵥ (fun h0 => ψ (x, h0))) h - sgn (b ⬝ᵥ x) * ψ (x, h)

lemma sgn_mul_self (z : ZMod 2) : sgn z * sgn z = 1 := by
  rcases zmod2_cases z with rfl | rfl <;> simp [sgn_zero, sgn_one]

lemma mulVec_Sm (X Z : Bits (Fin n) → Matrix β β ℂ) (a x : Bits (Fin n)) (v : β → ℂ) :
    (X a * Sm Z x) *ᵥ v = ∑ b : Bits (Fin n), sgn (b ⬝ᵥ x) • (X a *ᵥ (Z b *ᵥ v)) := by
  unfold Sm
  rw [Matrix.mul_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mulVec, Matrix.mulVec_mulVec]

/-- formula for `Vf` -/
lemma Vf_apply (X Z : Bits (Fin n) → Matrix β β ℂ) (ψ : Bits (Fin n) × β → ℂ)
    (y : Bits (Fin n)) (h : β) :
    Vf (actRight (rigidityIso X Z) ψ) (y, h) =
      (((2 : ℂ) ^ n)⁻¹ * ((2 : ℂ) ^ n)⁻¹) * ∑ x : Bits (Fin n), ∑ b : Bits (Fin n),
        sgn (b ⬝ᵥ x) * (X (y + x) *ᵥ (Z b *ᵥ (fun h0 => ψ (x, h0)))) h := by
  classical
  unfold Vf
  have hr0 : ((Real.sqrt 2 : ℂ)) ≠ 0 := by
    have : (Real.sqrt 2) ≠ 0 := by positivity
    exact_mod_cast this
  have hsq : ((Real.sqrt 2 : ℂ) ^ n)⁻¹ * ((Real.sqrt 2 : ℂ) ^ n)⁻¹ = ((2 : ℂ) ^ n)⁻¹ := by
    rw [← mul_inv, ← pow_add, ← two_mul, pow_mul, sqrt2_sq]
  have hφ : ∀ x : Bits (Fin n), actRight (rigidityIso X Z) ψ (x, ((h, y), x)) =
      cc n * ((X (y + x) * Sm Z x) *ᵥ (fun h0 => ψ (x, h0))) h := by
    intro x
    rw [actRight_apply]
    simp only [Matrix.mulVec, dotProduct, Phi_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun h0 _ => by ring)
  simp only [hφ]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [mulVec_Sm]
  unfold cc
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [← hsq]
  ring

end QubitTracking.Dev.R
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.R

open Dev.F45 (sgn_add sgn_one sgn_zero zmod2_cases sum_zero_of_flip char_sum card_bits zmod2_add_eq_zero)

variable {n : ℕ} {β : Type} [Fintype β] [DecidableEq β]

lemma add_add_self' (x y : Bits (Fin n)) : x + (y + x) = y := by
  have h : ∀ p q : ZMod 2, p + (q + p) = q := by decide
  funext i; exact h _ _

lemma normSq_sgn (z : ZMod 2) : Complex.normSq (sgn z) = 1 := by
  rcases zmod2_cases z with rfl | rfl <;> simp [sgn_zero, sgn_one]

lemma card_bits_real (n : ℕ) : (Fintype.card (Bits (Fin n)) : ℝ) = 2 ^ n := by
  simp [ZMod.card]

lemma sum_le_of_avg {ι : Type} [Fintype ι] (f : ι → ℝ) (ε : ℝ) (h : avg f ≤ ε) :
    ∑ i, f i ≤ (Fintype.card ι : ℝ) * ε := by
  unfold avg at h
  have hc : (0 : ℝ) < Fintype.card ι ∨ Fintype.card ι = 0 := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
    · exact Or.inr h0
    · exact Or.inl (by exact_mod_cast h0)
  rcases hc with hc | hc
  · have := mul_le_mul_of_nonneg_left h hc.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hc
    simp [hc]

lemma normSq_diffX (X : Bits (Fin n) → Matrix β β ℂ) (ψ : Bits (Fin n) × β → ℂ) (a : Bits (Fin n)) :
    normSq (fun p => actLeft (sigmaX a) ψ p - actRight (X a) ψ p) = ∑ x, normSq (eX X ψ a x) := by
  unfold normSq
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  refine Finset.sum_congr rfl (fun h _ => ?_)
  simp only [actLeft_sigmaX, actRight_apply, eX]
  rw [← Complex.normSq_neg, neg_sub]

lemma normSq_diffZ (Z : Bits (Fin n) → Matrix β β ℂ) (ψ : Bits (Fin n) × β → ℂ) (b : Bits (Fin n)) :
    normSq (fun p => actLeft (sigmaZ b) ψ p - actRight (Z b) ψ p) = ∑ x, normSq (eZ Z ψ b x) := by
  unfold normSq
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  refine Finset.sum_congr rfl (fun h _ => ?_)
  simp only [actLeft_sigmaZ, actRight_apply, eZ]
  rw [← Complex.normSq_neg, neg_sub]


/-- the `X`-error vector indexed by `(y, h)` -/
noncomputable def Rv (X : Bits (Fin n) → Matrix β β ℂ) (ψ : Bits (Fin n) × β → ℂ) (x : Bits (Fin n)) :
    Bits (Fin n) × β → ℂ :=
  fun p => eX X ψ (p.1 + x) x p.2

noncomputable def T1v (X : Bits (Fin n) → Matrix β β ℂ) (ψ : Bits (Fin n) × β → ℂ) :
    Bits (Fin n) × β → ℂ :=
  ((2 : ℂ) ^ n)⁻¹ • ∑ x : Bits (Fin n), Rv X ψ x

noncomputable def Qv (X Z : Bits (Fin n) → Matrix β β ℂ) (ψ : Bits (Fin n) × β → ℂ)
    (xb : Bits (Fin n) × Bits (Fin n)) : Bits (Fin n) × β → ℂ :=
  fun p => sgn (xb.2 ⬝ᵥ xb.1) * (X (p.1 + xb.1) *ᵥ eZ Z ψ xb.2 xb.1) p.2

noncomputable def T2v (X Z : Bits (Fin n) → Matrix β β ℂ) (ψ : Bits (Fin n) × β → ℂ) :
    Bits (Fin n) × β → ℂ :=
  (((2 : ℂ) ^ n)⁻¹ * ((2 : ℂ) ^ n)⁻¹) • ∑ xb : Bits (Fin n) × Bits (Fin n), Qv X Z ψ xb

lemma key_pt (X Z : Bits (Fin n) → Matrix β β ℂ) (ψ : Bits (Fin n) × β → ℂ)
    (y x b : Bits (Fin n)) (h : β) :
    sgn (b ⬝ᵥ x) * (X (y + x) *ᵥ (Z b *ᵥ (fun h0 => ψ (x, h0)))) h =
      sgn (b ⬝ᵥ x) * (X (y + x) *ᵥ eZ Z ψ b x) h + eX X ψ (y + x) x h + ψ (y, h) := by
  have e0 : eZ Z ψ b x = Z b *ᵥ (fun h0 => ψ (x, h0)) - sgn (b ⬝ᵥ x) • (fun h0 => ψ (x, h0)) := by
    funext h'; simp [eZ]
  have e1 : (X (y + x) *ᵥ eZ Z ψ b x) h =
      (X (y + x) *ᵥ (Z b *ᵥ (fun h0 => ψ (x, h0)))) h -
        sgn (b ⬝ᵥ x) * (X (y + x) *ᵥ (fun h0 => ψ (x, h0))) h := by
    rw [e0, Matrix.mulVec_sub, Matrix.mulVec_smul]; simp
  have e2 : eX X ψ (y + x) x h = (X (y + x) *ᵥ (fun h0 => ψ (x, h0))) h - ψ (y, h) := by
    unfold eX; rw [add_add_self']
  rw [e1, e2]
  have hss := sgn_mul_self (b ⬝ᵥ x)
  linear_combination (X (y + x) *ᵥ (fun h0 => ψ (x, h0))) h * hss

lemma decomp (X Z : Bits (Fin n) → Matrix β β ℂ) (ψ : Bits (Fin n) × β → ℂ) :
    Vf (actRight (rigidityIso X Z) ψ) = ψ + T1v X ψ + T2v X Z ψ := by
  classical
  funext ⟨y, h⟩
  simp only [Pi.add_apply]
  rw [Vf_apply]
  simp_rw [key_pt]
  simp only [T1v, T2v, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Rv, Qv, Fintype.sum_prod_type,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_bits, nsmul_eq_mul]
  have h2 : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp
  rw [← Finset.mul_sum]
  ring

end QubitTracking.Dev.R
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.R

open Dev.F45 (sgn_add sgn_one sgn_zero zmod2_cases sum_zero_of_flip char_sum card_bits zmod2_add_eq_zero)

variable {n : ℕ} {β : Type} [Fintype β] [DecidableEq β]

lemma norm_inv_two_pow (n : ℕ) : ‖((2 : ℂ) ^ n)⁻¹‖ = ((2 : ℝ) ^ n)⁻¹ := by
  simp [norm_inv, norm_pow]

lemma normSq_Rv (X : Bits (Fin n) → Matrix β β ℂ) (ψ : Bits (Fin n) × β → ℂ) (x : Bits (Fin n)) :
    normSq (Rv X ψ x) = ∑ a : Bits (Fin n), normSq (eX X ψ a x) := by
  unfold normSq Rv
  rw [Fintype.sum_prod_type]
  exact Fintype.sum_equiv (Equiv.addRight x) _ _ (fun y => rfl)

lemma T1_bound (X : Bits (Fin n) → Matrix β β ℂ) (ψ : Bits (Fin n) × β → ℂ) (ε : ℝ)
    (hX : avg (fun a : Bits (Fin n) =>
      normSq (fun p => actLeft (sigmaX a) ψ p - actRight (X a) ψ p)) ≤ ε) :
    (nrm (T1v X ψ)) ^ 2 ≤ ε := by
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have h1 := sq_nrm_sum_le (Finset.univ : Finset (Bits (Fin n))) (fun x => Rv X ψ x)
  simp only [nrm_sq, normSq_Rv, Finset.card_univ, card_bits_real] at h1
  have h2 : ∑ x : Bits (Fin n), ∑ a : Bits (Fin n), normSq (eX X ψ a x) ≤ 2 ^ n * ε := by
    rw [Finset.sum_comm]
    have := sum_le_of_avg _ ε hX
    simp only [normSq_diffX, card_bits_real] at this
    exact this
  have h3 : (nrm (T1v X ψ)) = ((2 : ℝ) ^ n)⁻¹ * nrm (∑ x : Bits (Fin n), Rv X ψ x) := by
    unfold T1v; rw [nrm_smul, norm_inv_two_pow]
  rw [h3, mul_pow]
  have h4 : (nrm (∑ x : Bits (Fin n), Rv X ψ x)) ^ 2 ≤ 2 ^ n * (2 ^ n * ε) :=
    by rw [nrm_sq]; exact h1.trans (mul_le_mul_of_nonneg_left h2 hN.le)
  calc ((2 : ℝ) ^ n)⁻¹ ^ 2 * (nrm (∑ x : Bits (Fin n), Rv X ψ x)) ^ 2
      ≤ ((2 : ℝ) ^ n)⁻¹ ^ 2 * (2 ^ n * (2 ^ n * ε)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = ε := by field_simp

lemma normSq_Qv (X Z : Bits (Fin n) → Matrix β β ℂ) (hX : ∀ a, IsObservable (X a))
    (ψ : Bits (Fin n) × β → ℂ) (xb : Bits (Fin n) × Bits (Fin n)) :
    normSq (Qv X Z ψ xb) = 2 ^ n * normSq (eZ Z ψ xb.2 xb.1) := by
  have hXX : ∀ a, (X a)ᴴ * X a = 1 := by
    intro a; rw [(hX a).1]; exact (hX a).2
  unfold normSq Qv
  rw [Fintype.sum_prod_type]
  have : ∀ y : Bits (Fin n), ∑ h : β, Complex.normSq
      (sgn (xb.2 ⬝ᵥ xb.1) * (X (y + xb.1) *ᵥ eZ Z ψ xb.2 xb.1) h) = normSq (eZ Z ψ xb.2 xb.1) := by
    intro y
    have h1 := normSq_mulVec (X (y + xb.1)) (hXX _) (eZ Z ψ xb.2 xb.1)
    unfold normSq at h1 ⊢
    rw [← h1]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [map_mul, normSq_sgn, one_mul]
  simp only [this, Finset.sum_const, Finset.card_univ, card_bits_real, nsmul_eq_mul]
  rfl


lemma T2_bound (X Z : Bits (Fin n) → Matrix β β ℂ) (hX : ∀ a, IsObservable (X a))
    (ψ : Bits (Fin n) × β → ℂ) (ε : ℝ)
    (hZ : avg (fun a : Bits (Fin n) =>
      normSq (fun p => actLeft (sigmaZ a) ψ p - actRight (Z a) ψ p)) ≤ ε) :
    (nrm (T2v X Z ψ)) ^ 2 ≤ ε := by
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have h1 := sq_nrm_sum_le (Finset.univ : Finset (Bits (Fin n) × Bits (Fin n))) (fun xb => Qv X Z ψ xb)
  simp only [nrm_sq, normSq_Qv X Z hX, Finset.card_univ, Fintype.card_prod, Nat.cast_mul,
    card_bits_real] at h1
  have h2 : ∑ xb : Bits (Fin n) × Bits (Fin n), (2 : ℝ) ^ n * normSq (eZ Z ψ xb.2 xb.1) ≤
      2 ^ n * (2 ^ n * ε) := by
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    refine mul_le_mul_of_nonneg_left ?_ hN.le
    rw [Finset.sum_comm]
    have := sum_le_of_avg _ ε hZ
    simp only [normSq_diffZ, card_bits_real] at this
    exact this
  have h3 : (nrm (T2v X Z ψ)) = (((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹) *
      nrm (∑ xb : Bits (Fin n) × Bits (Fin n), Qv X Z ψ xb) := by
    unfold T2v; rw [nrm_smul, norm_mul, norm_inv_two_pow]
  rw [h3, mul_pow]
  have h4 : (nrm (∑ xb : Bits (Fin n) × Bits (Fin n), Qv X Z ψ xb)) ^ 2 ≤
      (2 ^ n * 2 ^ n) * (2 ^ n * (2 ^ n * ε)) := by
    rw [nrm_sq]; exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  calc (((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹) ^ 2 * (nrm (∑ xb : Bits (Fin n) × Bits (Fin n), Qv X Z ψ xb)) ^ 2
      ≤ (((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹) ^ 2 * ((2 ^ n * 2 ^ n) * (2 ^ n * (2 ^ n * ε))) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = ε := by field_simp

end QubitTracking.Dev.R
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking

lemma final_arith (s v : ℝ) (hs : 0 ≤ s) (h : 1 - 2 * s ≤ v) : 1 - 4 * s ≤ v ^ 2 := by
  by_cases hc : 0 ≤ 1 - 2 * s
  · have h7 : (1 - 2 * s) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hc h 2
    nlinarith [sq_nonneg s]
  · nlinarith [sq_nonneg v]

open Dev.R in
theorem chk_lemma_7_6 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (β : Type) [Fintype β] [DecidableEq β] (ψ : Bits (Fin n) × β → ℂ),
        normSq ψ = 1 →
        ∀ (X Z : Bits (Fin n) → Matrix β β ℂ), (∀ a, IsObservable (X a)) → (∀ a, IsObservable (Z a)) →
        ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
          avg (fun a : Bits (Fin n) =>
            normSq (fun p => actLeft (sigmaX a) ψ p - actRight (X a) ψ p)) ≤ ε →
          avg (fun a : Bits (Fin n) =>
            normSq (fun p => actLeft (sigmaZ a) ψ p - actRight (Z a) ψ p)) ≤ ε →
          IsIsometry (rigidityIso X Z) ∧
            1 - C * Real.sqrt ε ≤ eprOverlap (actRight (rigidityIso X Z) ψ) := by
  refine ⟨4, by norm_num, ?_⟩
  intro n β _ _ ψ hψ X Z hX hZ ε h0 h1 hXe hZe
  refine ⟨isometry_rigidityIso X Z hX hZ, ?_⟩
  rw [eprOverlap_eq, ← nrm_sq]
  set V := Vf (actRight (rigidityIso X Z) ψ) with hV
  have hdec : V = ψ + T1v X ψ + T2v X Z ψ := decomp X Z ψ
  have hs0 : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
  have hT1 : nrm (T1v X ψ) ≤ Real.sqrt ε := by
    calc nrm (T1v X ψ) = Real.sqrt ((nrm (T1v X ψ)) ^ 2) := (Real.sqrt_sq (nrm_nonneg _)).symm
      _ ≤ Real.sqrt ε := Real.sqrt_le_sqrt (T1_bound X ψ ε hXe)
  have hT2 : nrm (T2v X Z ψ) ≤ Real.sqrt ε := by
    calc nrm (T2v X Z ψ) = Real.sqrt ((nrm (T2v X Z ψ)) ^ 2) := (Real.sqrt_sq (nrm_nonneg _)).symm
      _ ≤ Real.sqrt ε := Real.sqrt_le_sqrt (T2_bound X Z hX ψ ε hZe)
  have hψ1 : nrm ψ = 1 := by unfold nrm; rw [hψ]; simp
  have hψeq : ψ = V + (-1 : ℂ) • (T1v X ψ + T2v X Z ψ) := by
    rw [hdec]; funext p; simp; ring
  have a0 : nrm ψ = nrm (V + (-1 : ℂ) • (T1v X ψ + T2v X Z ψ)) := congrArg nrm hψeq
  have a1 := nrm_add_le V ((-1 : ℂ) • (T1v X ψ + T2v X Z ψ))
  have a2 := nrm_smul (-1 : ℂ) (T1v X ψ + T2v X Z ψ)
  have a3 := nrm_add_le (T1v X ψ) (T2v X Z ψ)
  have a4 : ‖(-1 : ℂ)‖ = 1 := by simp
  rw [a4, one_mul] at a2
  have h5 : nrm ψ ≤ nrm V + (nrm (T1v X ψ) + nrm (T2v X Z ψ)) := by
    linarith only [a0, a1, a2, a3]
  have h6 : 1 - 2 * Real.sqrt ε ≤ nrm V := by linarith only [h5, hψ1, hT1, hT2]
  exact final_arith (Real.sqrt ε) (nrm V) hs0 h6

end QubitTracking
end

theorem solution : type_of% @QubitTracking.chk_lemma_7_6 := @QubitTracking.chk_lemma_7_6
