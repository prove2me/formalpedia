-- Prove2me | solution 1 for XORFullTilt.Hardness.quantum_cubes
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:16:28.342812+00:00
-- url     : https://prove2.me/submissions/380a795b-8d69-4d0d-a3b8-a1281dcb5460

import Mathlib
import Definitions.hex_a2.hex_94.Def_XORFullTilt_Hardness_TiltedGame

open Matrix Kronecker

namespace QCaux

open XORFullTilt.Hardness
open scoped MatrixOrder ComplexOrder

variable {d e : ℕ}

/-! ### The Born weight `⟨P, Q⟩_ψ = Re ψ*(P ⊗ Q)ψ` -/

lemma born_add_left (ψ : State d e) (P₁ P₂ : Matrix (Fin d) (Fin d) ℂ)
    (Q : Matrix (Fin e) (Fin e) ℂ) : born ψ (P₁ + P₂) Q = born ψ P₁ Q + born ψ P₂ Q := by
  simp only [born, Matrix.add_kronecker, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

lemma born_add_right (ψ : State d e) (P : Matrix (Fin d) (Fin d) ℂ)
    (Q₁ Q₂ : Matrix (Fin e) (Fin e) ℂ) : born ψ P (Q₁ + Q₂) = born ψ P Q₁ + born ψ P Q₂ := by
  simp only [born, Matrix.kronecker_add, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

lemma born_sub_left (ψ : State d e) (P₁ P₂ : Matrix (Fin d) (Fin d) ℂ)
    (Q : Matrix (Fin e) (Fin e) ℂ) : born ψ (P₁ - P₂) Q = born ψ P₁ Q - born ψ P₂ Q := by
  have := born_add_left ψ (P₁ - P₂) P₂ Q
  rw [sub_add_cancel] at this
  linarith

lemma born_sub_right (ψ : State d e) (P : Matrix (Fin d) (Fin d) ℂ)
    (Q₁ Q₂ : Matrix (Fin e) (Fin e) ℂ) : born ψ P (Q₁ - Q₂) = born ψ P Q₁ - born ψ P Q₂ := by
  have := born_add_right ψ P (Q₁ - Q₂) Q₂
  rw [sub_add_cancel] at this
  linarith

lemma born_zero_left (ψ : State d e) (Q : Matrix (Fin e) (Fin e) ℂ) : born ψ 0 Q = 0 := by
  simp [born]

lemma born_one_one (ψ : State d e) : born ψ 1 1 = 1 := by
  simp only [born, Matrix.one_kronecker_one, Matrix.one_mulVec]
  have h := ψ.unit
  have : star ψ.vec ⬝ᵥ ψ.vec = ((∑ i, Complex.normSq (ψ.vec i) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  rw [this, h]; simp

lemma born_nonneg (ψ : State d e) {P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin e) (Fin e) ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ born ψ P Q := by
  have h := (hP.kronecker hQ).dotProduct_mulVec_nonneg ψ.vec
  exact (Complex.nonneg_iff.mp h).1

lemma effect_psd {A : Type} [Fintype A] (P : Measurement A d) (a : A) :
    (effect P a).PosSemidef := by
  have h : (0 : Matrix (Fin d) (Fin d) ℂ) ≤ (P.mats a).val := P.nonneg a
  exact Matrix.nonneg_iff_posSemidef.mp h

lemma effect_sum_bool (P : Measurement Bool d) : effect P true + effect P false = 1 := by
  have h := congrArg Subtype.val P.normalized
  simp only [Fintype.sum_bool] at h
  simpa [effect] using h

/-! ### Observables and their contraction property -/

lemma obs_herm (P : Measurement Bool d) : (observable P).IsHermitian := by
  unfold observable
  exact (effect_psd P false).isHermitian.sub (effect_psd P true).isHermitian

/-- `1 − A² ⪰ 0` for the observable `A = P_false − P_true` of a two-outcome POVM. -/
lemma one_sub_obs_sq_psd (P : Measurement Bool d) :
    (1 - observable P * observable P).PosSemidef := by
  set Pf := effect P false with hPf
  set Pt := effect P true with hPt
  have hsum : Pt + Pf = 1 := effect_sum_bool P
  have hPt' : Pt = 1 - Pf := by rw [← hsum]; abel
  have hf := effect_psd P false
  have ht := effect_psd P true
  rw [← hPf] at hf; rw [← hPt] at ht
  have hM : (Pt * Pf * Pt + Pf * Pt * Pf).PosSemidef := by
    have h1 : (Pt * Pf * Ptᴴ).PosSemidef := hf.mul_mul_conjTranspose_same Pt
    have h2 : (Pf * Pt * Pfᴴ).PosSemidef := ht.mul_mul_conjTranspose_same Pf
    rw [ht.isHermitian.eq] at h1
    rw [hf.isHermitian.eq] at h2
    exact h1.add h2
  have key : 1 - observable P * observable P =
      (Pt * Pf * Pt + Pf * Pt * Pf) + (Pt * Pf * Pt + Pf * Pt * Pf) +
        ((Pt * Pf * Pt + Pf * Pt * Pf) + (Pt * Pf * Pt + Pf * Pt * Pf)) := by
    simp only [observable, ← hPf, ← hPt]
    rw [hPt']
    noncomm_ring
  rw [key]
  exact (hM.add hM).add (hM.add hM)

/-- `⟨A², 1⟩_ψ ≤ 1` for `1 − A² ⪰ 0`. -/
lemma born_sq_left_le (ψ : State d e) (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : (1 - A * A).PosSemidef) : born ψ (A * A) 1 ≤ 1 := by
  have h := born_nonneg ψ hA PosSemidef.one
  rw [born_sub_left, born_one_one] at h
  linarith

lemma born_sq_right_le (ψ : State d e) (B : Matrix (Fin e) (Fin e) ℂ)
    (hB : (1 - B * B).PosSemidef) : born ψ 1 (B * B) ≤ 1 := by
  have h := born_nonneg ψ PosSemidef.one hB
  rw [born_sub_right, born_one_one] at h
  linarith

/-! ### Vector form -/

/-- `⟨A, B⟩_ψ = Re ⟨(A ⊗ 1)ψ, (1 ⊗ B)ψ⟩` for Hermitian `A`. -/
lemma born_eq_inner (ψ : State d e) (A : Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin e) (Fin e) ℂ)
    (hA : A.IsHermitian) :
    born ψ A B = (star ((A ⊗ₖ (1 : Matrix (Fin e) (Fin e) ℂ)) *ᵥ ψ.vec) ⬝ᵥ
      (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ B) *ᵥ ψ.vec)).re := by
  rw [born, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_kronecker,
    conjTranspose_one, hA.eq, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

lemma born_sq_left_eq (ψ : State d e) (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    born ψ (A * A) 1 = (star ((A ⊗ₖ (1 : Matrix (Fin e) (Fin e) ℂ)) *ᵥ ψ.vec) ⬝ᵥ
      ((A ⊗ₖ (1 : Matrix (Fin e) (Fin e) ℂ)) *ᵥ ψ.vec)).re := by
  rw [born, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_kronecker,
    conjTranspose_one, hA.eq, ← mul_kronecker_mul, Matrix.mul_one]

lemma born_sq_right_eq (ψ : State d e) (B : Matrix (Fin e) (Fin e) ℂ) (hB : B.IsHermitian) :
    born ψ 1 (B * B) = (star (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ B) *ᵥ ψ.vec) ⬝ᵥ
      (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ B) *ᵥ ψ.vec)).re := by
  rw [born, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_kronecker,
    conjTranspose_one, hB.eq, ← mul_kronecker_mul, Matrix.mul_one]

/-- The sign pattern of the cube games: `+1` on the diagonal, `−1` off it. -/
def sgn (x y : Fin 4) : ℝ := if x = y then 1 else -1

/-- The sum-of-squares identity behind the operator-norm bound `‖2I − J‖ = 2`. -/
lemma scalar_identity (u v : Fin 4 → ℂ) :
    (∑ x, Complex.normSq (u x) + ∑ x, Complex.normSq (v x)) -
      ∑ x, ∑ y, sgn x y * (star (u x) * v y).re =
      ∑ x, Complex.normSq (u x - v x + (∑ y, v y) / 2) := by
  simp (config := {decide := true}) only [Fin.sum_univ_four, sgn, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply, Complex.add_re,
    Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.div_re, Complex.div_im, ite_true,
    ite_false, Fin.isValue]
  norm_num
  ring

/-- Pointwise inequality behind the operator-norm bound `‖2I − J‖ = 2`. -/
lemma scalar_bound (u v : Fin 4 → ℂ) :
    ∑ x, ∑ y, sgn x y * (star (u x) * v y).re ≤
      ∑ x, Complex.normSq (u x) + ∑ x, Complex.normSq (v x) := by
  have h := scalar_identity u v
  have h0 : 0 ≤ ∑ x, Complex.normSq (u x - v x + (∑ y, v y) / 2) :=
    Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _
  linarith

/-- `∑_{x,y} s_{xy} Re⟨u_x, v_y⟩ ≤ 8` for vectors of norm at most one. -/
lemma vector_bound {ι : Type} [Fintype ι] (u v : Fin 4 → ι → ℂ)
    (hu : ∀ x, (star (u x) ⬝ᵥ u x).re ≤ 1) (hv : ∀ y, (star (v y) ⬝ᵥ v y).re ≤ 1) :
    ∑ x, ∑ y, sgn x y * (star (u x) ⬝ᵥ v y).re ≤ 8 := by
  have hre : ∀ (a b : ι → ℂ), (star a ⬝ᵥ b).re = ∑ i, (star (a i) * b i).re := by
    intro a b; simp [dotProduct, Complex.re_sum]
  have hn : ∀ a : ι → ℂ, (star a ⬝ᵥ a).re = ∑ i, Complex.normSq (a i) := by
    intro a; rw [hre]; refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.normSq_apply, Complex.mul_re]
  have step : ∑ x, ∑ y, sgn x y * (star (u x) ⬝ᵥ v y).re =
      ∑ i, ∑ x, ∑ y, sgn x y * (star (u x i) * v y i).re := by
    calc ∑ x, ∑ y, sgn x y * (star (u x) ⬝ᵥ v y).re
        = ∑ x, ∑ y, ∑ i, sgn x y * (star (u x i) * v y i).re := by
          simp only [hre, Finset.mul_sum]
      _ = ∑ x, ∑ i, ∑ y, sgn x y * (star (u x i) * v y i).re :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ i, ∑ x, ∑ y, sgn x y * (star (u x i) * v y i).re := Finset.sum_comm
  rw [step]
  calc ∑ i, ∑ x, ∑ y, sgn x y * (star (u x i) * v y i).re
      ≤ ∑ i, (∑ x, Complex.normSq (u x i) + ∑ x, Complex.normSq (v x i)) :=
        Finset.sum_le_sum fun i _ => scalar_bound (fun x => u x i) (fun x => v x i)
    _ = ∑ x, (star (u x) ⬝ᵥ u x).re + ∑ x, (star (v x) ⬝ᵥ v x).re := by
        rw [Finset.sum_add_distrib]
        simp only [hn]
        rw [Finset.sum_comm, Finset.sum_comm (f := fun i x => Complex.normSq (v x i))]
    _ ≤ ∑ _x : Fin 4, (1 : ℝ) + ∑ _x : Fin 4, (1 : ℝ) := by
        gcongr with x _ x _
        · exact hu x
        · exact hv x
    _ = 8 := by simp; norm_num

/-- The bias bound for observables with `A² ≤ 1`, `B² ≤ 1`. -/
lemma bias_bound (ψ : State d e) (A : Fin 4 → Matrix (Fin d) (Fin d) ℂ)
    (B : Fin 4 → Matrix (Fin e) (Fin e) ℂ) (hAh : ∀ x, (A x).IsHermitian)
    (hBh : ∀ y, (B y).IsHermitian) (hA : ∀ x, (1 - A x * A x).PosSemidef)
    (hB : ∀ y, (1 - B y * B y).PosSemidef) :
    ∑ x, ∑ y, sgn x y * born ψ (A x) (B y) ≤ 8 := by
  simp only [fun x y => born_eq_inner ψ (A x) (B y) (hAh x)]
  apply vector_bound
  · intro x; rw [← born_sq_left_eq ψ (A x) (hAh x)]; exact born_sq_left_le ψ _ (hA x)
  · intro y; rw [← born_sq_right_eq ψ (B y) (hBh y)]; exact born_sq_right_le ψ _ (hB y)


/-! ### Value identities -/

lemma xor_term (ψ : State d e) (P : Measurement Bool d) (Q : Measurement Bool e) (f : Bool) :
    ∑ a, ∑ b, (if decide ((a ^^ b) = f) = true then (1 : ℝ) else 0) *
        born ψ (effect P a) (effect Q b) =
      1 / 2 + (if f then -1 else 1) / 2 * born ψ (observable P) (observable Q) := by
  have h1 := born_one_one ψ
  rw [← effect_sum_bool P, ← effect_sum_bool Q, born_add_left, born_add_right,
    born_add_right] at h1
  have h2 : born ψ (observable P) (observable Q) =
      born ψ (effect P false) (effect Q false) - born ψ (effect P false) (effect Q true) -
        (born ψ (effect P true) (effect Q false) - born ψ (effect P true) (effect Q true)) := by
    simp only [observable, born_sub_left, born_sub_right]; ring
  rw [h2]
  cases f <;> simp [Fintype.sum_bool] <;> linarith

lemma tilt_term (ψ : State d e) (P : Measurement Bool d) (Q : Measurement Bool e) (f : Bool) :
    ∑ a, ∑ b, (if decide (b = f) = true then (1 : ℝ) else 0) *
        born ψ (effect P a) (effect Q b) =
      1 / 2 + (if f then -1 else 1) / 2 * born ψ 1 (observable Q) := by
  have hP : ∀ Q' : Matrix (Fin e) (Fin e) ℂ,
      born ψ (effect P true) Q' + born ψ (effect P false) Q' = born ψ 1 Q' := by
    intro Q'; rw [← born_add_left, effect_sum_bool]
  have h1 := born_one_one ψ
  rw [← effect_sum_bool Q, born_add_right] at h1
  have h2 : born ψ 1 (observable Q) =
      born ψ 1 (effect Q false) - born ψ 1 (effect Q true) := by
    simp only [observable, born_sub_right]
  rw [h2]
  have e1 := hP (effect Q true)
  have e2 := hP (effect Q false)
  cases f <;> simp [Fintype.sum_bool] <;> linarith

lemma sgn_eq (x y : Fin 4) : (if decide (x ≠ y) then (-1 : ℝ) else 1) = sgn x y := by
  by_cases h : x = y <;> simp [sgn, h]

lemma cube_value (S : QuantumStrategy (Fin 4) (Fin 4) Bool Bool d e) :
    strategyValue cube.game S = 1 / 2 + (1 / 32) *
      ∑ x, ∑ y, sgn x y * born S.state (observable (S.alice x)) (observable (S.bob y)) := by
  have hμ : ∀ x y, cube.game.μ x y = 1 / 16 := fun _ _ => rfl
  have hD : ∀ x y a b, cube.game.D x y a b = decide ((a ^^ b) = decide (x ≠ y)) :=
    fun _ _ _ _ => rfl
  unfold strategyValue
  simp only [hμ, hD, mul_assoc, ← Finset.mul_sum]
  simp only [xor_term, sgn_eq, Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num
  rw [mul_add]
  congr 1
  · norm_num
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring

/-- Alice's effective observables in the tilted cube game (`1` at the ignored question). -/
noncomputable def tiltObs (S : QuantumStrategy (Fin 4) (Fin 4) Bool Bool d e) (x : Fin 4) :
    Matrix (Fin d) (Fin d) ℂ :=
  if x = 0 then 1 else observable (S.alice x)

lemma tilted_value (S : QuantumStrategy (Fin 4) (Fin 4) Bool Bool d e) :
    strategyValue tiltedCube.game S = 1 / 2 + (1 / 32) *
      ∑ x, ∑ y, sgn x y * born S.state (tiltObs S x) (observable (S.bob y)) := by
  have hμ : ∀ x y, tiltedCube.game.μ x y = 1 / 16 := fun _ _ => rfl
  have hD : ∀ x y a b, tiltedCube.game.D x y a b =
      decide ((if x = 0 then b else (a ^^ b)) = decide (x ≠ y)) := fun _ _ _ _ => rfl
  unfold strategyValue
  simp only [hμ, hD, mul_assoc, ← Finset.mul_sum]
  have hterm : ∀ x y, ∑ a, ∑ b,
      (if decide ((if x = 0 then b else (a ^^ b)) = decide (x ≠ y)) = true then (1 : ℝ) else 0) *
        born S.state (effect (S.alice x) a) (effect (S.bob y) b) =
      1 / 2 + sgn x y / 2 * born S.state (tiltObs S x) (observable (S.bob y)) := by
    intro x y
    by_cases hx : x = 0
    · simp only [hx, if_true, tiltObs]
      rw [tilt_term, sgn_eq]
    · simp only [hx, if_false, tiltObs]
      rw [xor_term, sgn_eq]
  simp only [hterm, Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num
  rw [mul_add]
  congr 1
  · norm_num
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring

lemma cube_le (S : QuantumStrategy (Fin 4) (Fin 4) Bool Bool d e) :
    strategyValue cube.game S ≤ 3 / 4 := by
  rw [cube_value]
  have := bias_bound S.state (fun x => observable (S.alice x)) (fun y => observable (S.bob y))
    (fun x => obs_herm _) (fun y => obs_herm _) (fun x => one_sub_obs_sq_psd _)
    (fun y => one_sub_obs_sq_psd _)
  linarith

lemma tilted_le (S : QuantumStrategy (Fin 4) (Fin 4) Bool Bool d e) :
    strategyValue tiltedCube.game S ≤ 3 / 4 := by
  rw [tilted_value]
  have hh : ∀ x, (tiltObs S x).IsHermitian := by
    intro x; unfold tiltObs; split_ifs
    · exact isHermitian_one
    · exact obs_herm _
  have hp : ∀ x, (1 - tiltObs S x * tiltObs S x).PosSemidef := by
    intro x; unfold tiltObs; split_ifs
    · simp only [Matrix.mul_one, sub_self]; exact PosSemidef.zero
    · exact one_sub_obs_sq_psd _
  have := bias_bound S.state (tiltObs S) (fun y => observable (S.bob y)) hh
    (fun y => obs_herm _) hp (fun y => one_sub_obs_sq_psd _)
  linarith


/-! ### A deterministic strategy of value `3/4` -/

/-- The one-dimensional measurement answering `c` deterministically. -/
noncomputable def detMeas (c : Bool) : Measurement Bool 1 where
  mats a := if a = c then 1 else 0
  nonneg a := by
    split_ifs
    · change (0 : Matrix (Fin 1) (Fin 1) ℂ) ≤ 1
      exact (Matrix.PosSemidef.one : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosSemidef).nonneg
    · exact le_rfl
  normalized := by cases c <;> simp

/-- The one-dimensional unit state. -/
noncomputable def st1 : State 1 1 where
  vec := fun _ => 1
  unit := by simp

lemma effect_det (c a : Bool) : effect (detMeas c) a = if a = c then 1 else 0 := by
  cases a <;> cases c <;> rfl

lemma born_det (c c' a b : Bool) :
    born st1 (effect (detMeas c) a) (effect (detMeas c') b) =
      if a = c ∧ b = c' then 1 else 0 := by
  rw [effect_det, effect_det]
  by_cases ha : a = c <;> by_cases hb : b = c' <;>
    simp [ha, hb, born, st1, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply]

/-- Answers `0, 0, 1, 1` (as `false, false, true, true`). -/
def gAns : Fin 4 → Bool := ![false, false, true, true]

noncomputable def detStrat : QuantumStrategy (Fin 4) (Fin 4) Bool Bool 1 1 where
  state := st1
  alice x := detMeas (gAns x)
  bob y := detMeas (gAns y)

lemma det_value_sum {G : MIPRE.Game (Fin 4) (Fin 4) Bool Bool} :
    strategyValue G detStrat =
      ∑ x, ∑ y, G.μ x y * (if G.D x y (gAns x) (gAns y) then 1 else 0) := by
  unfold strategyValue
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [detStrat, born_det]
  rw [Finset.sum_eq_single (gAns x)]
  · rw [Finset.sum_eq_single (gAns y)]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [ha]
  · simp

lemma cube_det : strategyValue cube.game detStrat = 3 / 4 := by
  rw [det_value_sum]
  have hμ : ∀ x y, cube.game.μ x y = 1 / 16 := fun _ _ => rfl
  have hD : ∀ x y a b, cube.game.D x y a b = decide ((a ^^ b) = decide (x ≠ y)) :=
    fun _ _ _ _ => rfl
  simp only [hμ, hD]
  simp (config := {decide := true}) [Fin.sum_univ_four, gAns]
  norm_num

lemma tilted_det : strategyValue tiltedCube.game detStrat = 3 / 4 := by
  rw [det_value_sum]
  have hμ : ∀ x y, tiltedCube.game.μ x y = 1 / 16 := fun _ _ => rfl
  have hD : ∀ x y a b, tiltedCube.game.D x y a b =
      decide ((if x = 0 then b else (a ^^ b)) = decide (x ≠ y)) := fun _ _ _ _ => rfl
  simp only [hμ, hD]
  simp (config := {decide := true}) [Fin.sum_univ_four, gAns]
  norm_num

lemma value_eq {G : MIPRE.Game (Fin 4) (Fin 4) Bool Bool}
    (hle : ∀ (d e : ℕ) (S : QuantumStrategy (Fin 4) (Fin 4) Bool Bool d e),
      strategyValue G S ≤ 3 / 4)
    (hdet : strategyValue G detStrat = 3 / 4) : quantumValue G = 3 / 4 := by
  unfold quantumValue
  apply IsGreatest.csSup_eq
  refine ⟨⟨1, 1, detStrat, hdet.symm⟩, ?_⟩
  rintro v ⟨d, e, S, rfl⟩
  exact hle d e S

end QCaux

open XORFullTilt.Hardness

open QCaux in
/-- Lemma 3.6, p.18. -/
theorem solution :
    quantumValue tiltedCube.game = (3/4 : ℝ) ∧
    quantumValue cube.game = (3/4 : ℝ) :=
  ⟨value_eq (fun _ _ S => tilted_le S) tilted_det, value_eq (fun _ _ S => cube_le S) cube_det⟩
