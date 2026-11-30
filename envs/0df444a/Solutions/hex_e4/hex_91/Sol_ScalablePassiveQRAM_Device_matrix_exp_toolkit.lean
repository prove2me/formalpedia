-- Prove2me | solution 1 for ScalablePassiveQRAM.Device.matrix_exp_toolkit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:41:52.367841+00:00
-- url     : https://prove2.me/submissions/30d8b673-69d1-42ae-b17b-c651f3a6b6b2

import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Mathlib

open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device

set_option backward.isDefEq.respectTransparency false in
theorem mexp_series {a : Type} [Fintype a] [DecidableEq a] (X : Matrix a a ℂ) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • X ^ n) (NormedSpace.exp X) :=
  open scoped Matrix.Norms.Operator in NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X

theorem mexp_intertwine {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (X : Matrix a a ℂ) (Y : Matrix b b ℂ) (V : Matrix a b ℂ) (h : X * V = V * Y) :
    NormedSpace.exp X * V = V * NormedSpace.exp Y := by
  have hp : ∀ n : ℕ, X ^ n * V = V * Y ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  let gR : Matrix a a ℂ →+ Matrix a b ℂ :=
    { toFun := fun M => M * V, map_zero' := Matrix.zero_mul V,
      map_add' := fun M N => Matrix.add_mul M N V }
  let gL : Matrix b b ℂ →+ Matrix a b ℂ :=
    { toFun := fun M => V * M, map_zero' := Matrix.mul_zero V,
      map_add' := fun M N => Matrix.mul_add V M N }
  have h1 := (mexp_series X).map gR (Continuous.matrix_mul continuous_id continuous_const)
  have h2 := (mexp_series Y).map gL (Continuous.matrix_mul continuous_const continuous_id)
  have heq : (gR ∘ fun n : ℕ => ((n.factorial : ℂ)⁻¹) • X ^ n) =
      (gL ∘ fun n : ℕ => ((n.factorial : ℂ)⁻¹) • Y ^ n) := by
    funext n
    simp only [Function.comp, gR, gL, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Matrix.smul_mul, Matrix.mul_smul, hp]
  rw [heq] at h1
  exact h1.unique h2

theorem mexp_add {a : Type} [Fintype a] [DecidableEq a] (X Y : Matrix a a ℂ)
    (h : Commute X Y) : NormedSpace.exp (X + Y) = NormedSpace.exp X * NormedSpace.exp Y :=
  Matrix.exp_add_of_commute X Y h

theorem evolve_unitary {a : Type} [Fintype a] [DecidableEq a] (A : Op a) (t : ℝ)
    (hA : A.IsHermitian) :
    (evolve A t).conjTranspose * evolve A t = 1 ∧ evolve A t * (evolve A t).conjTranspose = 1 := by
  unfold evolve
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hA.eq]
  have hs : star (-(t:ℂ) * Complex.I) = -(-(t:ℂ) * Complex.I) := by
    simp [Complex.conj_ofReal]
  rw [hs]
  have hc : Commute ((-(-(t:ℂ) * Complex.I)) • A) ((-(t:ℂ) * Complex.I) • A) :=
    ((Commute.refl A).smul_left _).smul_right _
  constructor
  · rw [← mexp_add _ _ hc, neg_smul, neg_add_cancel, NormedSpace.exp_zero]
  · rw [← mexp_add _ _ hc.symm, neg_smul, add_neg_cancel, NormedSpace.exp_zero]

theorem evolve_add {a : Type} [Fintype a] [DecidableEq a] (A B : Op a) (t : ℝ)
    (h : A * B = B * A) : evolve (A + B) t = evolve A t * evolve B t := by
  unfold evolve
  rw [smul_add]
  exact mexp_add _ _ (((show Commute A B from h).smul_left _).smul_right _)

theorem evolve_comm {a : Type} [Fintype a] [DecidableEq a] (A B : Op a) (t : ℝ)
    (h : A * B = B * A) : evolve A t * B = B * evolve A t := by
  unfold evolve
  exact (Commute.smul_left (show Commute A B from h) _).exp_left

theorem evolve_diagonal {a : Type} [Fintype a] [DecidableEq a] (d : a → ℂ) (t : ℝ) :
    evolve (Matrix.diagonal d) t =
      Matrix.diagonal (fun i => Complex.exp (-(t:ℂ) * Complex.I * d i)) := by
  unfold evolve
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  rfl

theorem toE_continuous {a : Type} [Fintype a] [DecidableEq a] :
    Continuous (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := a)) :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := a)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional

set_option backward.isDefEq.respectTransparency false in
theorem toE_exp {a : Type} [Fintype a] [DecidableEq a] (X : Matrix a a ℂ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp X) =
      NormedSpace.exp (Matrix.toEuclideanCLM (𝕜 := ℂ) X) :=
  open scoped Matrix.Norms.Operator in
  NormedSpace.map_exp (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := a)) toE_continuous X

set_option backward.isDefEq.respectTransparency false in
theorem toE_G_deriv {a : Type} [Fintype a] [DecidableEq a] (X Y : Matrix a a ℂ) (u : ℂ) :
    HasDerivAt (fun v : ℂ => Matrix.toEuclideanCLM (𝕜 := ℂ)
        (NormedSpace.exp (v • X) * NormedSpace.exp (v • Y)))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (u • X) * X * NormedSpace.exp (u • Y) +
        NormedSpace.exp (u • X) * (Y * NormedSpace.exp (u • Y)))) u := by
  open scoped Matrix.Norms.Operator in
  have h := (hasDerivAt_exp_smul_const X u).mul (hasDerivAt_exp_smul_const' Y u)
  open scoped Matrix.Norms.Operator in
  let L : Matrix a a ℂ →L[ℂ] (EuclideanSpace ℂ a →L[ℂ] EuclideanSpace ℂ a) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := a)).toAlgEquiv.toLinearMap
  open scoped Matrix.Norms.Operator in
  exact L.hasFDerivAt.comp_hasDerivAt u h

theorem toE_unitary_norm {a : Type} [Fintype a] [DecidableEq a] (U : Matrix a a ℂ)
    (hU : Uᴴ * U = 1) : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ ≤ 1 := by
  have h : star (Matrix.toEuclideanCLM (𝕜 := ℂ) U) * Matrix.toEuclideanCLM (𝕜 := ℂ) U = 1 := by
    rw [← map_star, ← map_mul, Matrix.star_eq_conjTranspose, hU, map_one]
  have hn : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, h]; exact ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) U)]

theorem evolve_duhamel {a : Type} [Fintype a] [DecidableEq a] (A B : Op a) (t : ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    spectralNorm (evolve A t - evolve B t) ≤ |t| * spectralNorm (A - B) := by
  set X : Matrix a a ℂ := Complex.I • A
  set Y : Matrix a a ℂ := (-Complex.I) • B
  let G : ℂ → Matrix a a ℂ := fun v => NormedSpace.exp (v • X) * NormedSpace.exp (v • Y)
  let D : ℝ → Matrix a a ℂ := fun s => NormedSpace.exp ((s:ℂ) • X) * X *
      NormedSpace.exp ((s:ℂ) • Y) + NormedSpace.exp ((s:ℂ) • X) * (Y * NormedSpace.exp ((s:ℂ) • Y))
  have hG : ∀ s : ℝ, HasDerivAt (fun r : ℝ => Matrix.toEuclideanCLM (𝕜 := ℂ) (G r))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (D s)) s := by
    intro s
    have h := (toE_G_deriv X Y (s:ℂ)).scomp s Complex.ofRealCLM.hasDerivAt
    simpa [Function.comp_def, G, D] using h
  have eX : ∀ s : ℝ, (s:ℂ) • X = (-(((-s:ℝ)):ℂ) * Complex.I) • A := by
    intro s; simp only [X, smul_smul]; congr 1; push_cast; ring
  have eY : ∀ s : ℝ, (s:ℂ) • Y = (-(s:ℂ) * Complex.I) • B := by
    intro s; simp only [Y, smul_smul]; congr 1; ring
  have uX : ∀ s : ℝ, (NormedSpace.exp ((s:ℂ) • X))ᴴ * NormedSpace.exp ((s:ℂ) • X) = 1 := by
    intro s; rw [eX]; exact (evolve_unitary A (-s) hA).1
  have uY : ∀ s : ℝ, (NormedSpace.exp ((s:ℂ) • Y))ᴴ * NormedSpace.exp ((s:ℂ) • Y) = 1 := by
    intro s; rw [eY]; exact (evolve_unitary B s hB).1
  have hb : ∀ s : ℝ, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (D s)‖ ≤ spectralNorm (A - B) := by
    intro s
    have e : D s = NormedSpace.exp ((s:ℂ) • X) * (Complex.I • (A - B)) *
        NormedSpace.exp ((s:ℂ) • Y) := by
      have hxy : Complex.I • (A - B) = X + Y := by
        simp only [X, Y, neg_smul, sub_eq_add_neg, smul_add, smul_neg]
      simp only [D]
      rw [hxy, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc (NormedSpace.exp _) Y]
    rw [e, map_mul, map_mul, map_smul]
    have n1 := toE_unitary_norm _ (uX s)
    have n2 := toE_unitary_norm _ (uY s)
    have hI : ‖Complex.I • Matrix.toEuclideanCLM (𝕜 := ℂ) (A - B)‖ = spectralNorm (A - B) := by
      rw [norm_smul, Complex.norm_I, one_mul]; rfl
    have hsn : 0 ≤ spectralNorm (A - B) := norm_nonneg _
    calc _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((s:ℂ) • X)) *
            (Complex.I • Matrix.toEuclideanCLM (𝕜 := ℂ) (A - B))‖ *
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((s:ℂ) • Y))‖ := norm_mul_le _ _
      _ ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((s:ℂ) • X))‖ *
            ‖Complex.I • Matrix.toEuclideanCLM (𝕜 := ℂ) (A - B)‖) * 1 := by
          gcongr
          exact norm_mul_le _ _
      _ ≤ (1 * spectralNorm (A - B)) * 1 := by rw [hI]; gcongr
      _ = spectralNorm (A - B) := by ring
  have mvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r : ℝ => Matrix.toEuclideanCLM (𝕜 := ℂ) (G r)) (s := Set.univ) (x := 0) (y := t)
    (fun s _ => (hG s).hasDerivWithinAt) (fun s _ => hb s) convex_univ trivial trivial
  have hG0 : G ((0:ℝ):ℂ) = 1 := by
    simp only [G, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, Matrix.mul_one]
  simp only [hG0, map_one, sub_zero, Real.norm_eq_abs] at mvt
  set W := evolve A t
  have hW : W * NormedSpace.exp ((t:ℂ) • X) = 1 := by
    have hc : Commute ((-(t:ℂ) * Complex.I) • A) ((t:ℂ) • X) := by
      simp only [X, smul_smul]; exact ((Commute.refl A).smul_left _).smul_right _
    simp only [W, evolve]
    rw [← mexp_add _ _ hc]
    simp only [X, smul_smul, ← add_smul]
    simp
  have key : W - evolve B t = W * (1 - G t) := by
    have hGt : G t = NormedSpace.exp ((t:ℂ) • X) * evolve B t := by
      simp only [G, evolve]; rw [eY]
    rw [hGt, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  have hWn : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) W‖ ≤ 1 :=
    toE_unitary_norm _ (evolve_unitary A t hA).1
  unfold spectralNorm
  rw [key, map_mul, map_sub, map_one]
  calc _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) W‖ *
          ‖1 - Matrix.toEuclideanCLM (𝕜 := ℂ) (G t)‖ := norm_mul_le _ _
    _ ≤ 1 * (spectralNorm (A - B) * |t|) := by
        gcongr
        rw [norm_sub_rev]; exact mvt
    _ = |t| * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A - B)‖ := by unfold spectralNorm; ring

theorem matrix_exp_toolkit_all :
    (∀ {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      (A : Op a) (B : Op b) (V : Matrix a b ℂ) (t : ℝ),
      A * V = V * B → evolve A t * V = V * evolve B t) ∧
    (∀ {a : Type} [Fintype a] [DecidableEq a] (A : Op a) (t : ℝ), A.IsHermitian →
      (evolve A t).conjTranspose * evolve A t = 1 ∧ evolve A t * (evolve A t).conjTranspose = 1) ∧
    (∀ {a : Type} [Fintype a] [DecidableEq a] (A B : Op a) (t : ℝ), A * B = B * A →
      evolve (A + B) t = evolve A t * evolve B t) ∧
    (∀ {a : Type} [Fintype a] [DecidableEq a] (A B : Op a) (t : ℝ), A * B = B * A →
      evolve A t * B = B * evolve A t) ∧
    (∀ {a : Type} [Fintype a] [DecidableEq a] (d : a → ℂ) (t : ℝ),
      evolve (Matrix.diagonal d) t = Matrix.diagonal (fun i => Complex.exp (-(t:ℂ) * Complex.I * d i))) ∧
    (∀ {a : Type} [Fintype a] [DecidableEq a] (A B : Op a) (t : ℝ), A.IsHermitian → B.IsHermitian →
      spectralNorm (evolve A t - evolve B t) ≤ |t| * spectralNorm (A - B)) := by
  refine ⟨?_, fun A t hA => evolve_unitary A t hA, fun A B t h => evolve_add A B t h,
    fun A B t h => evolve_comm A B t h, fun d t => evolve_diagonal d t,
    fun A B t hA hB => evolve_duhamel A B t hA hB⟩
  intro a b _ _ _ _ A B V t h
  unfold evolve
  apply mexp_intertwine
  rw [Matrix.smul_mul, Matrix.mul_smul, h]

end ScalablePassiveQRAM.Device

open ScalablePassiveQRAM.Device

section
local instance mexpSolDecidable' (p : Prop) : Decidable p := Classical.propDecidable p
local instance mexpSolDecidableEq' (a : Type) : DecidableEq a := Classical.decEq a

theorem solution :
    (∀ {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      (A : Op a) (B : Op b) (V : Matrix a b ℂ) (t : ℝ),
      A * V = V * B → evolve A t * V = V * evolve B t) ∧
    (∀ {a : Type} [Fintype a] [DecidableEq a] (A : Op a) (t : ℝ), A.IsHermitian →
      (evolve A t).conjTranspose * evolve A t = 1 ∧ evolve A t * (evolve A t).conjTranspose = 1) ∧
    (∀ {a : Type} [Fintype a] [DecidableEq a] (A B : Op a) (t : ℝ), A * B = B * A →
      evolve (A + B) t = evolve A t * evolve B t) ∧
    (∀ {a : Type} [Fintype a] [DecidableEq a] (A B : Op a) (t : ℝ), A * B = B * A →
      evolve A t * B = B * evolve A t) ∧
    (∀ {a : Type} [Fintype a] [DecidableEq a] (d : a → ℂ) (t : ℝ),
      evolve (Matrix.diagonal d) t = Matrix.diagonal (fun i => Complex.exp (-(t:ℂ) * Complex.I * d i))) ∧
    (∀ {a : Type} [Fintype a] [DecidableEq a] (A B : Op a) (t : ℝ), A.IsHermitian → B.IsHermitian →
      spectralNorm (evolve A t - evolve B t) ≤ |t| * spectralNorm (A - B)) := by
  refine ⟨?_, fun A t hA => evolve_unitary A t hA, fun A B t h => evolve_add A B t h,
    fun A B t h => evolve_comm A B t h, fun d t => evolve_diagonal d t,
    fun A B t hA hB => evolve_duhamel A B t hA hB⟩
  intro a b _ _ _ _ A B V t h
  unfold evolve
  apply mexp_intertwine
  rw [Matrix.smul_mul, Matrix.mul_smul, h]
end
