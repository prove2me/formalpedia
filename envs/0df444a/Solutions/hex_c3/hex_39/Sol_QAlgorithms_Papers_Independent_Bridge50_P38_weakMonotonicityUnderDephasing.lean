-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Bridge50.P38.weakMonotonicityUnderDephasing
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:44:47.770182+00:00
-- url     : https://prove2.me/submissions/682b2903-66c5-4fa1-8e42-ddfb584af409

import Definitions.hex_a6.hex_97.Def_QAlgorithms_Papers_Independent_Bridge50_P38

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder

open QAlgorithms

open QAlgorithms.Papers.Independent.Bridge50.P38


open QAlgorithms.Papers.Independent.Information100.P80 (log2)

open QAlgorithms.Papers.Independent.Information100.P63 (normalQuantile)

open QAlgorithms.Papers.Independent.Dependency50.P36
  (relativeEntropyFinite pairInformationVariance)

open QAlgorithms.Papers.Independent.Dependency50.P35
  (columnProjector pinch marginalAB marginalAC)

open QAlgorithms.Papers.Independent.Information100.P22
  (densityPurification singleUseInformation coherentInformation)

open QAlgorithms.Papers.Independent.Gap48.P23 (CompletelyPositive)

attribute [local instance] Classical.propDecidable Classical.decEq

variable {A B C : Type} [Fintype A] [DecidableEq A]

variable [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]


open scoped MatrixOrder Kronecker

lemma p38_rootSum (d : ℕ) [NeZero d] (a b : Fin d) :
    ∑ j : Fin d, (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a.val + 1 : ℕ) : ℂ) / (d : ℂ)) *
      conj (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((b.val + 1 : ℕ) : ℂ) / (d : ℂ)))) ^ (j : ℕ) =
      if a = b then (d : ℂ) else 0 := by
  have hd : d ≠ 0 := NeZero.ne d
  set ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ)) with hζdef
  have hζ : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have he : ∀ k : ℕ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k : ℕ) : ℂ) / (d : ℂ)) = ζ ^ k := by
    intro k
    rw [hζdef, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hc : conj ζ = ζ⁻¹ := by
    rw [hζdef, ← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    simp [map_div₀, Complex.conj_ofReal]
    rw [show (starRingEnd ℂ) 2 = 2 from map_ofNat _ 2]
    ring
  rw [he, he, map_pow, hc, inv_pow]
  set w := ζ ^ (a.val + 1) * (ζ ^ (b.val + 1))⁻¹ with hw
  rw [Fin.sum_univ_eq_sum_range (fun j => w ^ j) d]
  by_cases hab : a = b
  · subst hab
    have : w = 1 := by rw [hw]; exact mul_inv_cancel₀ (pow_ne_zero _ hζ0)
    simp [this]
  · rw [if_neg hab]
    have hw1 : w ≠ 1 := by
      intro h1
      apply hab
      have h2 : ζ ^ (a.val + 1) = ζ ^ (b.val + 1) := by
        rw [hw] at h1
        exact (mul_inv_eq_one₀ (pow_ne_zero _ hζ0)).mp h1
      rw [pow_succ, pow_succ] at h2
      have h3 := mul_right_cancel₀ hζ0 h2
      exact Fin.ext (hζ.pow_inj a.isLt b.isLt h3)
    have hwd : w ^ d = 1 := by
      rw [hw, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm (a.val+1), mul_comm (b.val+1),
        pow_mul, pow_mul, hζ.pow_eq_one]
      simp
    rw [geom_sum_eq hw1, hwd, sub_self, zero_div]

lemma p38_pinch_clock (d : ℕ) [NeZero d]
    (U : Matrix.unitaryGroup (Fin d) ℂ) (rho : Matrix (Fin d) (Fin d) ℂ) :
      pinch (U : Matrix (Fin d) (Fin d) ℂ) rho = ((d : ℂ)⁻¹) •
        ∑ j : Fin d, conjSuperop (basisClock U ^ j.val) rho := by
  set W : Matrix (Fin d) (Fin d) ℂ := (U : Matrix (Fin d) (Fin d) ℂ) with hWdef
  have h1 : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have h2 : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  set e : Fin d → ℂ := fun k => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k.val + 1 : ℕ) : ℂ) / (d : ℂ)) with he
  have hD : QAlgorithms.Papers.Independent.Gap48.P03.clockUnitary d = Matrix.diagonal e := rfl
  have hpow : ∀ j : ℕ, basisClock U ^ j = W * Matrix.diagonal (fun k => e k ^ j) * Wᴴ := by
    intro j
    induction j with
    | zero => simp [h2]
    | succ j ih =>
      rw [pow_succ, ih, basisClock, hD, ← hWdef]
      have : Matrix.diagonal (fun k => e k ^ (j+1)) = Matrix.diagonal (fun k => e k ^ j) * Matrix.diagonal e := by
        rw [Matrix.diagonal_mul_diagonal]; congr 1
      rw [this]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Wᴴ W, h1, Matrix.one_mul]
  set M := Wᴴ * rho * W with hM
  have hrho : rho = W * M * Wᴴ := by
    rw [hM]; simp only [← Matrix.mul_assoc]; rw [h2, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_one]
  have hcp : ∀ k, columnProjector W k = W * Matrix.single k k 1 * Wᴴ := by
    intro k; ext a b
    simp [columnProjector, Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, ite_and]
  have hL : pinch W rho = W * (∑ k, Matrix.single k k (1:ℂ) * M * Matrix.single k k 1) * Wᴴ := by
    rw [pinch, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcp, hrho]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, h1, Matrix.one_mul, ← Matrix.mul_assoc Wᴴ W, h1, Matrix.one_mul]
  have hR : ∀ j : Fin d, conjSuperop (basisClock U ^ j.val) rho =
      W * (Matrix.diagonal (fun k => e k ^ j.val) * M * (Matrix.diagonal (fun k => e k ^ j.val))ᴴ) * Wᴴ := by
    intro j
    rw [hpow, conjSuperop, hrho]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, h1, Matrix.one_mul, ← Matrix.mul_assoc Wᴴ W, h1, Matrix.one_mul]
  rw [hL]
  simp_rw [hR]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
    Matrix.mul_diagonal, smul_eq_mul, Pi.star_apply, star_pow]
  have hrs : ∑ j : Fin d, (e a * conj (e b)) ^ (j : ℕ) = if a = b then (d : ℂ) else 0 :=
    p38_rootSum d a b
  have hR2 : ∑ x : Fin d, e a ^ (x:ℕ) * M a b * star (e b) ^ (x:ℕ) =
      M a b * ∑ x : Fin d, (e a * conj (e b)) ^ (x:ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_pow]; simp only [Complex.star_def]; ring
  rw [hR2, hrs]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp only [Matrix.mul_apply, Matrix.single_apply, ite_and]
  by_cases hab : a = b
  · subst hab; simp [hd]; field_simp
  · simp [hab]; intro h; exact absurd h.symm hab

lemma p38_trace_nonneg {I : Type} [Fintype I] [DecidableEq I] (X Y S : Matrix I I ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (hS : Sᴴ = S) :
    0 ≤ (X * S * Y * S).trace.re := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  have h : (star B * B * S * Y * S).trace = ((S * Bᴴ)ᴴ * Y * (S * Bᴴ)).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hS, Matrix.star_eq_conjTranspose]
    rw [show Bᴴ * B * S * Y * S = Bᴴ * (B * S * Y * S) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h]
  exact (RCLike.nonneg_iff.mp (hY.conjTranspose_mul_mul_same (S * Bᴴ)).trace_nonneg).1

lemma p38_FA_conj {d : ℕ} {B : Type} [Fintype B] [DecidableEq B] (Y : Matrix (Fin d) (Fin d) ℂ)
    (X : Matrix (Fin d × B) (Fin d × B) ℂ) :
    firstAction (T := B) (conjSuperop Y) X =
      (Y ⊗ₖ (1 : Matrix B B ℂ)) * X * ((Y ⊗ₖ (1 : Matrix B B ℂ)))ᴴ := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [firstAction, conjSuperop, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, star_zero, star_one, apply_ite (star : ℂ → ℂ)]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [Matrix.mul_apply]
  rw [Finset.sum_mul]

lemma p38_clock_unitary {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (basisClock U)ᴴ * basisClock U = 1 := by
  have h1 : (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  have h2 : (U : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have hD : (QAlgorithms.Papers.Independent.Gap48.P03.clockUnitary d)ᴴ *
      QAlgorithms.Papers.Independent.Gap48.P03.clockUnitary d = 1 := by
    rw [QAlgorithms.Papers.Independent.Gap48.P03.clockUnitary, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext k
    simp only [Pi.star_apply, Complex.star_def]
    rw [Complex.conj_mul', Complex.norm_exp]
    simp
  simp only [basisClock, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U : Matrix (Fin d) (Fin d) ℂ)ᴴ (U : Matrix (Fin d) (Fin d) ℂ), h1,
    Matrix.one_mul, ← Matrix.mul_assoc (QAlgorithms.Papers.Independent.Gap48.P03.clockUnitary d)ᴴ, hD,
    Matrix.one_mul, h2]

lemma p38_Q_inv {I : Type} [Fintype I] [DecidableEq I] (V X S : Matrix I I ℂ)
    (h1 : Vᴴ * V = 1) (h2 : V * Vᴴ = 1) (hc : S * V = V * S) :
    (V * X * Vᴴ * S * (V * X * Vᴴ) * S).trace = (X * S * X * S).trace := by
  have e1 : Vᴴ * S * V = S := by rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have e2 : Vᴴ * S = S * Vᴴ := by
    calc Vᴴ * S = Vᴴ * S * (V * Vᴴ) := by rw [h2, Matrix.mul_one]
      _ = (Vᴴ * S * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = S * Vᴴ := by rw [e1]
  have : V * X * Vᴴ * S * (V * X * Vᴴ) * S = V * (X * S * X * S * Vᴴ) := by
    calc V * X * Vᴴ * S * (V * X * Vᴴ) * S = V * X * (Vᴴ * S * V) * X * (Vᴴ * S) := by
          simp only [Matrix.mul_assoc]
      _ = V * (X * S * X * S * Vᴴ) := by rw [e1, e2]; simp only [Matrix.mul_assoc]
  rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc, h1, Matrix.mul_one]

lemma p38_FA_pinch {d : ℕ} [NeZero d] {B : Type} [Fintype B] [DecidableEq B]
    (U : Matrix.unitaryGroup (Fin d) ℂ) (X : Matrix (Fin d × B) (Fin d × B) ℂ) :
    firstAction (T := B) (pinch (U : Matrix (Fin d) (Fin d) ℂ)) X =
      ((d : ℂ)⁻¹) • ∑ j : Fin d, firstAction (T := B) (conjSuperop (basisClock U ^ j.val)) X := by
  ext p q
  simp only [firstAction]
  show pinch _ (Matrix.of fun i j => X (i, p.2) (j, q.2)) p.1 q.1 = _
  rw [p38_pinch_clock]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rfl

lemma p38_kron_pow {d : ℕ} {B : Type} [Fintype B] [DecidableEq B] (Z : Matrix (Fin d) (Fin d) ℂ) (j : ℕ) :
    (Z ^ j) ⊗ₖ (1 : Matrix B B ℂ) = (Z ⊗ₖ (1 : Matrix B B ℂ)) ^ j := by
  induction j with
  | zero => simp [Matrix.one_kronecker_one]
  | succ j ih => rw [pow_succ, pow_succ, ← ih, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem solution {d : ℕ} [NeZero d] [Nonempty B]
    (L : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hL : CompletelyPositive (L : Superop (Fin d) B))
    (U : Matrix.unitaryGroup (Fin d) ℂ)
    (sigma : Matrix (Fin d × B) (Fin d × B) ℂ) (hsigma : IsDensityMatrix sigma)
    (hinvariant : firstAction (conjSuperop (basisClock U)) sigma = sigma) :
    (1 / (d : ℝ)) * collisionExponential
      (idTensorSuperop L (pureDensity (finiteMaxEntangled (Fin d)))) sigma ≤
    collisionExponential
      (firstAction (pinch (U : Matrix (Fin d) (Fin d) ℂ)) (idTensorSuperop L
        (pureDensity (finiteMaxEntangled (Fin d))))) sigma := by
  set rho := idTensorSuperop (L : Superop (Fin d) B) (pureDensity (finiteMaxEntangled (Fin d))) with hrho
  have hpsd0 : (pureDensity (finiteMaxEntangled (Fin d))).PosSemidef := by
    have := Matrix.posSemidef_vecMulVec_self_star (finiteMaxEntangled (Fin d) : Fin d × Fin d → ℂ)
    convert this using 1
    ext a b
    simp [pureDensity, Matrix.vecMulVec_apply]
  have hrhoP : rho.PosSemidef := hL d _ hpsd0
  set Z := basisClock U with hZ
  set V : Matrix (Fin d × B) (Fin d × B) ℂ := Z ⊗ₖ (1 : Matrix B B ℂ) with hV
  have hV1 : Vᴴ * V = 1 := by
    rw [hV, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hZ, p38_clock_unitary,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one]
  have hV2 : V * Vᴴ = 1 := mul_eq_one_comm.mp hV1
  have hsV : V * sigma * Vᴴ = sigma := by rw [← p38_FA_conj]; exact hinvariant
  have hcomm : Commute sigma V := by
    show sigma * V = V * sigma
    conv_lhs => rw [← hsV]
    rw [Matrix.mul_assoc, hV1, Matrix.mul_one]
  set S := cfc (fun x : ℝ => (Real.sqrt x)⁻¹) sigma with hS
  have hSV : Commute S V := hcomm.cfc_real _
  have hSh : Sᴴ = S := (cfc_predicate (fun x : ℝ => (Real.sqrt x)⁻¹) sigma : IsSelfAdjoint S)
  set r : Fin d → Matrix (Fin d × B) (Fin d × B) ℂ :=
    fun j => firstAction (T := B) (conjSuperop (Z ^ j.val)) rho with hr
  have hrj : ∀ j : Fin d, r j = V ^ j.val * rho * (V ^ j.val)ᴴ := by
    intro j; rw [hr]; dsimp only; rw [p38_FA_conj, p38_kron_pow]
  have hrP : ∀ j, (r j).PosSemidef := by
    intro j; rw [hrj]; exact hrhoP.mul_mul_conjTranspose_same _
  have hdiag : ∀ j, (r j * S * r j * S).trace = (rho * S * rho * S).trace := by
    intro j
    rw [hrj]
    have h1 : (V ^ j.val)ᴴ * V ^ j.val = 1 := by
      have hc : Commute Vᴴ V := by
        show Vᴴ * V = V * Vᴴ
        rw [hV1, hV2]
      rw [Matrix.conjTranspose_pow, ← hc.mul_pow, hV1, one_pow]
    have h2 : V ^ j.val * (V ^ j.val)ᴴ = 1 := mul_eq_one_comm.mp h1
    have := p38_Q_inv (V ^ j.val) rho S h1 h2 (hSV.pow_right j.val).eq
    rw [← this]
  have hexp : firstAction (pinch (U : Matrix (Fin d) (Fin d) ℂ)) rho = ((d : ℂ)⁻¹) • ∑ j, r j :=
    p38_FA_pinch U rho
  have hdC : ((d : ℂ)⁻¹) = (((d : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  show (1/(d:ℝ)) * (rho * S * rho * S).trace.re ≤
    ((firstAction (pinch (U : Matrix (Fin d) (Fin d) ℂ)) rho) * S *
      (firstAction (pinch (U : Matrix (Fin d) (Fin d) ℂ)) rho) * S).trace.re
  rw [hexp]
  have hT : ((((d : ℂ)⁻¹) • ∑ j, r j) * S * (((d : ℂ)⁻¹) • ∑ j, r j) * S).trace =
      (((d : ℝ)⁻¹ * (d : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j, ∑ k, (r j * S * r k * S).trace := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.trace_sum, smul_eq_mul, hdC]
    push_cast
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [hT, Complex.re_ofReal_mul, Complex.re_sum]
  simp only [Complex.re_sum]
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hlow : ∑ j : Fin d, (rho * S * rho * S).trace.re ≤ ∑ j : Fin d, ∑ k : Fin d, (r j * S * r k * S).trace.re := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← hdiag j]
    exact Finset.single_le_sum (f := fun k => (r j * S * r k * S).trace.re)
      (fun k _ => p38_trace_nonneg _ _ _ (hrP j) (hrP k) hSh) (Finset.mem_univ j)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlow
  have hpos : 0 ≤ (d : ℝ)⁻¹ * (d : ℝ)⁻¹ := by positivity
  calc 1 / (d : ℝ) * (rho * S * rho * S).trace.re
      = (d : ℝ)⁻¹ * (d : ℝ)⁻¹ * ((d : ℝ) * (rho * S * rho * S).trace.re) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow hpos

end
