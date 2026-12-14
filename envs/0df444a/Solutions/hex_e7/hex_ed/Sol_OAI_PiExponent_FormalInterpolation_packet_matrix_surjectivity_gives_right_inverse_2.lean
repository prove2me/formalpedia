-- Prove2me | solution 2 for OAI.PiExponent.FormalInterpolation.packet_matrix_surjectivity_gives_right_inverse
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:35:32.666583+00:00
-- url     : https://prove2.me/submissions/fe4f88e3-f2c8-4d2b-9f40-eab941158d1e

import Definitions.hex_82.hex_10.Def_OAI_PiExponent_LogarithmicCenterIdeals
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
open OAI.PiExponent OAI.PiExponent.DeterminantContradiction OAI.PiExponent.FormalInterpolation

open OAI.PiExponent.FormalInterpolation

namespace P2M_e7edc581

open MvPowerSeries

variable {n : ℕ}

/-- weight of an exponent vector -/
noncomputable def wt (ws : Fin (n + 1) → ℝ) (e : Fin (n + 1) →₀ ℕ) : ℝ :=
  ∑ i, ws i * (e i : ℝ)

/-- all monomials of `f` have weight at least `α` -/
def WtGe (ws : Fin (n + 1) → ℝ) (α : ℝ) (f : MvPowerSeries (Fin (n + 1)) ℂ) : Prop :=
  ∀ e, coeff e f ≠ 0 → α ≤ wt ws e

lemma wt_add (ws : Fin (n + 1) → ℝ) (a b : Fin (n + 1) →₀ ℕ) :
    wt ws (a + b) = wt ws a + wt ws b := by
  simp only [wt, Finsupp.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]

lemma wtGe_one (ws : Fin (n + 1) → ℝ) : WtGe ws 0 (1 : MvPowerSeries (Fin (n + 1)) ℂ) := by
  classical
  intro e he
  rw [MvPowerSeries.coeff_one] at he
  by_cases h : e = 0
  · subst h; simp [wt]
  · rw [if_neg h] at he; exact absurd rfl he

lemma wtGe_mul {ws : Fin (n + 1) → ℝ} {α β : ℝ} {f g : MvPowerSeries (Fin (n + 1)) ℂ}
    (hf : WtGe ws α f) (hg : WtGe ws β g) : WtGe ws (α + β) (f * g) := by
  classical
  intro e he
  rw [MvPowerSeries.coeff_mul] at he
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have h1 := hf p.1 (left_ne_zero_of_mul hne)
  have h2 := hg p.2 (right_ne_zero_of_mul hne)
  rw [Finset.mem_antidiagonal] at hp
  rw [← hp, wt_add]
  linarith

lemma wtGe_pow {ws : Fin (n + 1) → ℝ} {α : ℝ} {f : MvPowerSeries (Fin (n + 1)) ℂ}
    (hf : WtGe ws α f) (k : ℕ) : WtGe ws (k * α) (f ^ k) := by
  induction k with
  | zero => simpa using wtGe_one ws
  | succ k ih =>
    rw [pow_succ]
    have := wtGe_mul ih hf
    convert this using 1
    push_cast; ring

lemma wtGe_prod {ws : Fin (n + 1) → ℝ} {a : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) ℂ}
    (ha : ∀ s, WtGe ws (ws s) (a s)) (d : Fin (n + 1) →₀ ℕ) :
    WtGe ws (wt ws d) (d.prod fun s k => a s ^ k) := by
  classical
  rw [Finsupp.prod_fintype _ _ (fun s => pow_zero _)]
  have key : ∀ t : Finset (Fin (n + 1)),
      WtGe ws (∑ s ∈ t, (d s : ℝ) * ws s) (∏ s ∈ t, a s ^ d s) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using wtGe_one ws
    | insert s t hs ih =>
      rw [Finset.prod_insert hs, Finset.sum_insert hs]
      exact wtGe_mul (wtGe_pow (ha s) (d s)) ih
  have := key Finset.univ
  convert this using 1
  simp only [wt]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

lemma coeff_liftSeries (f : PowerSeries ℂ) (e : Fin (n + 1) →₀ ℕ) :
    coeff e (liftSeries n f) =
      if Finsupp.tail e = 0 then PowerSeries.coeff (e 0) f else 0 := by
  classical
  have h := coeff_coeff_finSuccEquiv (R := ℂ) (n := n) (liftSeries n f) (k := e 0)
    (x := Finsupp.tail e)
  rw [Finsupp.cons_tail] at h
  rw [← h]
  show coeff (Finsupp.tail e) (PowerSeries.coeff (e 0) (finSuccEquiv ℂ n
    ((finSuccEquiv ℂ n).symm (PowerSeries.map MvPowerSeries.C f)))) = _
  rw [AlgEquiv.apply_symm_apply, PowerSeries.coeff_map, MvPowerSeries.coeff_C]

lemma liftSeries_X : liftSeries n (PowerSeries.X : PowerSeries ℂ) = MvPowerSeries.X 0 := by
  show (finSuccEquiv ℂ n).symm (PowerSeries.map MvPowerSeries.C PowerSeries.X) = _
  rw [PowerSeries.map_X, AlgEquiv.symm_apply_eq, finSuccEquiv_X_zero]

lemma liftSeries_C (z : ℂ) : liftSeries n (PowerSeries.C z) = MvPowerSeries.C z := by
  show (finSuccEquiv ℂ n).symm (PowerSeries.map MvPowerSeries.C (PowerSeries.C z)) = _
  rw [PowerSeries.map_C, AlgEquiv.symm_apply_eq, finSuccEquiv_C]

/-- truncated logarithms as power series -/
noncomputable def Gs (T : Fin n → ℕ) (i : Fin n) : PowerSeries ℂ :=
  ((InterpolationMatrix.truncatedLog (T i) : Polynomial ℂ) : PowerSeries ℂ)

lemma coeff_Gs (T : Fin n → ℕ) (i : Fin n) (k : ℕ) :
    PowerSeries.coeff k (Gs T i) =
      if k < T i then PowerSeries.coeff k (PowerSeries.log ℂ) else 0 := by
  simp only [Gs, Polynomial.coeff_coe, InterpolationMatrix.truncatedLog, PowerSeries.coeff_trunc]

/-- the jet map with the truncated logarithms -/
noncomputable def JG (T : Fin n → ℕ) (c : Fin n → ℂ) :
    MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] MvPowerSeries (Fin (n + 1)) ℂ :=
  MvPolynomial.aeval (Fin.cases (1 + MvPowerSeries.X 0)
    (fun i => MvPowerSeries.C (c i) + MvPowerSeries.X i.succ + liftSeries n (Gs T i)))

/-- the substitution correcting the logarithm to its truncation -/
noncomputable def sa (T : Fin n → ℕ) : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) ℂ :=
  Fin.cases (MvPowerSeries.X 0)
    (fun i => MvPowerSeries.X i.succ - liftSeries n (PowerSeries.log ℂ - Gs T i))

lemma hasSubst_sa (T : Fin n → ℕ) : HasSubst (sa T) := by
  classical
  apply hasSubst_of_constantCoeff_zero
  intro s
  refine Fin.cases ?_ (fun i => ?_) s
  · simp [sa]
  · show constantCoeff (MvPowerSeries.X i.succ - liftSeries n (PowerSeries.log ℂ - Gs T i)) = 0
    rw [map_sub, MvPowerSeries.constantCoeff_X, zero_sub, neg_eq_zero,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_liftSeries]
    have ht : Finsupp.tail (0 : Fin (n + 1) →₀ ℕ) = 0 := by
      ext j; simp [Finsupp.tail_apply]
    rw [if_pos ht, map_sub, coeff_Gs]
    simp

lemma single_of_tail {d : Fin (n + 1) →₀ ℕ} (hd : Finsupp.tail d = 0) :
    d = Finsupp.single 0 (d 0) := by
  conv_lhs => rw [← Finsupp.cons_tail d, hd, Finsupp.cons_zero_eq_single_zero]

lemma prod_sa_of_tail (T : Fin n → ℕ) (d : Fin (n + 1) →₀ ℕ) (hd : Finsupp.tail d = 0) :
    (d.prod fun s k => sa T s ^ k) = MvPowerSeries.X 0 ^ (d 0) := by
  conv_lhs => rw [single_of_tail hd]
  rw [Finsupp.prod_single_index (by simp)]
  simp [sa]

lemma subst_liftSeries (T : Fin n → ℕ) (f : PowerSeries ℂ) :
    subst (sa T) (liftSeries n f) = liftSeries n f := by
  classical
  ext e
  rw [coeff_subst (hasSubst_sa T), finsum_eq_single _ e]
  · by_cases he : Finsupp.tail e = 0
    · rw [prod_sa_of_tail T e he, MvPowerSeries.coeff_X_pow, if_pos (single_of_tail he),
        smul_eq_mul, mul_one]
    · rw [coeff_liftSeries, if_neg he, zero_smul]
  · intro d hd
    by_cases hdt : Finsupp.tail d = 0
    · rw [prod_sa_of_tail T d hdt, MvPowerSeries.coeff_X_pow]
      have : ¬ e = Finsupp.single 0 (d 0) := by
        intro h; apply hd
        rw [h]; exact single_of_tail hdt
      rw [if_neg this, smul_zero]
    · rw [coeff_liftSeries, if_neg hdt, zero_smul]

lemma subst_formalJet (T : Fin n → ℕ) (c : Fin n → ℂ) (P : MvPolynomial (Fin (n + 1)) ℂ) :
    subst (sa T) (formalJet c P) = JG T c P := by
  have h : (substAlgHom (R := ℂ) (hasSubst_sa T)).comp (formalJet c) = JG T c := by
    apply MvPolynomial.algHom_ext
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp only [AlgHom.comp_apply, formalJet, JG, MvPolynomial.aeval_X, Fin.cases_zero]
      rw [map_add, map_one, substAlgHom_X]
      rfl
    · simp only [AlgHom.comp_apply, formalJet, JG, MvPolynomial.aeval_X, Fin.cases_succ, map_add,
        coe_substAlgHom]
      rw [subst_X (hasSubst_sa T), subst_liftSeries, subst_C]
      simp only [sa, Fin.cases_succ, map_sub]
      ring
  have := congrArg (fun φ => φ P) h
  simpa using this

lemma wtGe_sa (ws : Fin (n + 1) → ℝ) (hws0 : 0 ≤ ws 0) (T : Fin n → ℕ)
    (hT : ∀ i, ws i.succ ≤ (T i : ℝ) * ws 0) (s : Fin (n + 1)) :
    WtGe ws (ws s) (sa T s) := by
  classical
  have hX : ∀ k : Fin (n + 1),
      WtGe ws (ws k) (MvPowerSeries.X k : MvPowerSeries (Fin (n + 1)) ℂ) := by
    intro k e he
    rw [MvPowerSeries.coeff_X] at he
    by_cases h : e = Finsupp.single k 1
    · subst h
      simp [wt, Finsupp.single_apply]
    · rw [if_neg h] at he; exact absurd rfl he
  refine Fin.cases ?_ (fun i => ?_) s
  · simpa [sa] using hX 0
  · intro e he
    have he' : coeff e (MvPowerSeries.X i.succ : MvPowerSeries (Fin (n + 1)) ℂ) -
        coeff e (liftSeries n (PowerSeries.log ℂ - Gs T i)) ≠ 0 := by
      rw [← map_sub]; exact he
    by_cases h1 : coeff e (MvPowerSeries.X i.succ : MvPowerSeries (Fin (n + 1)) ℂ) = 0
    · rw [h1, zero_sub, neg_ne_zero, coeff_liftSeries] at he'
      split_ifs at he' with ht
      · rw [map_sub, coeff_Gs] at he'
        have hle : T i ≤ e 0 := by
          by_contra hlt
          push Not at hlt
          rw [if_pos hlt, sub_self] at he'
          exact he' rfl
        have hzero : ∀ j : Fin n, e j.succ = 0 := fun j => by
          have := congrArg (fun f => f j) ht
          simpa [Finsupp.tail_apply] using this
        have hwt : wt ws e = ws 0 * (e 0 : ℝ) := by
          simp [wt, Fin.sum_univ_succ, hzero]
        show ws i.succ ≤ wt ws e
        rw [hwt]
        calc ws i.succ ≤ (T i : ℝ) * ws 0 := hT i
          _ ≤ ws 0 * (e 0 : ℝ) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) hws0
      · exact absurd rfl he'
    · exact hX i.succ e h1

lemma subst_vanish (ws : Fin (n + 1) → ℝ) (hws0 : 0 ≤ ws 0) (T : Fin n → ℕ)
    (hT : ∀ i, ws i.succ ≤ (T i : ℝ) * ws 0) (H : ℝ) (F : MvPowerSeries (Fin (n + 1)) ℂ)
    (hF : ∀ d, wt ws d < H → coeff d F = 0) (e : Fin (n + 1) →₀ ℕ) (he : wt ws e < H) :
    coeff e (subst (sa T) F) = 0 := by
  classical
  rw [coeff_subst (hasSubst_sa T)]
  apply finsum_eq_zero_of_forall_eq_zero
  intro d
  by_cases hd : wt ws d < H
  · rw [hF d hd, zero_smul]
  · have h0 : coeff e (d.prod fun s k => sa T s ^ k) = 0 := by
      by_contra hne
      have := wtGe_prod (wtGe_sa ws hws0 T hT) d e hne
      linarith
    rw [h0, smul_zero]

/-- the polynomial-in-`X₀` lift -/
noncomputable def liftP (n : ℕ) : Polynomial ℂ →+* MvPowerSeries (Fin (n + 1)) ℂ :=
  (liftSeries n).comp (Polynomial.coeToPowerSeries.ringHom)

noncomputable def iota : MvPolynomial (Fin n) (Polynomial ℂ) →+* MvPowerSeries (Fin (n + 1)) ℂ :=
  MvPolynomial.eval₂Hom (liftP n) (fun i => MvPowerSeries.X i.succ)

lemma coeff_iota (F : MvPolynomial (Fin n) (Polynomial ℂ)) (e : Fin (n + 1) →₀ ℕ) :
    coeff e (iota F) = (F.coeff (Finsupp.tail e)).coeff (e 0) := by
  classical
  induction F using MvPolynomial.induction_on generalizing e with
  | C p =>
    rw [show iota (MvPolynomial.C p) = liftSeries n (p : PowerSeries ℂ) from
      MvPolynomial.eval₂Hom_C _ _ _, coeff_liftSeries, MvPolynomial.coeff_C]
    split_ifs with h1 h2 h2
    · simp [Polynomial.coeff_coe]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, MvPolynomial.coeff_add, Polynomial.coeff_add]
  | mul_X p i hp =>
    rw [map_mul, show iota (MvPolynomial.X i) = (MvPowerSeries.X i.succ :
      MvPowerSeries (Fin (n + 1)) ℂ) from MvPolynomial.eval₂Hom_X' _ _ _,
      MvPowerSeries.X_def, MvPowerSeries.coeff_mul_monomial, MvPolynomial.coeff_mul_X']
    have hiff : Finsupp.single i.succ 1 ≤ e ↔ i ∈ (Finsupp.tail e).support := by
      rw [Finsupp.single_le_iff, Finsupp.mem_support_iff, Finsupp.tail_apply]
      omega
    by_cases h : Finsupp.single i.succ 1 ≤ e
    · rw [if_pos h, if_pos (hiff.mp h), mul_one, hp]
      have h1 : Finsupp.tail (e - Finsupp.single i.succ 1) =
          Finsupp.tail e - Finsupp.single i 1 := by
        ext j
        simp only [Finsupp.tail_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply,
          Fin.succ_inj]
      have h2 : (e - Finsupp.single i.succ 1 : Fin (n + 1) →₀ ℕ) 0 = e 0 := by
        simp
      rw [h1, h2]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h')), Polynomial.coeff_zero]

lemma iota_monomialImage (r : Fin n → ℂ) (T : Fin n → ℕ) (j : ℕ) (col : Fin (n + 1) → ℕ) :
    iota (InterpolationMatrix.monomialImage r (fun i => InterpolationMatrix.truncatedLog (T i))
        j (col 0) (fun i => col i.succ)) =
      JG T (fun i => (j : ℂ) * r i)
        (MvPolynomial.monomial (InterpolationMatrix.exponentVector col) 1) := by
  classical
  have hP : ∀ p : Polynomial ℂ, iota (n := n) (MvPolynomial.C p) = liftSeries n (p : PowerSeries ℂ) :=
    fun p => MvPolynomial.eval₂Hom_C _ _ _
  have hX : ∀ i : Fin n, iota (n := n) (MvPolynomial.X i) = MvPowerSeries.X i.succ :=
    fun i => MvPolynomial.eval₂Hom_X' _ _ _
  simp only [InterpolationMatrix.monomialImage, map_mul, map_prod, map_pow, map_add, hP, hX,
    Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_C, liftSeries_X, liftSeries_C]
  rw [JG, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_succ]
  simp only [map_one, one_mul, Fin.cases_zero, Fin.cases_succ]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have hev : (InterpolationMatrix.exponentVector col) i.succ = col i.succ := rfl
  rw [hev, Gs, map_mul]
  ring

lemma entry_eq (r : Fin n → ℂ) (T : Fin n → ℕ) (j : ℕ) (row col : Fin (n + 1) → ℕ) :
    InterpolationMatrix.entry r (fun i => InterpolationMatrix.truncatedLog (T i)) j (row 0)
        (fun i => row i.succ) (col 0) (fun i => col i.succ) =
      coeff (InterpolationMatrix.exponentVector row)
        (JG T (fun i => (j : ℂ) * r i)
          (MvPolynomial.monomial (InterpolationMatrix.exponentVector col) 1)) := by
  rw [← iota_monomialImage, coeff_iota]
  rfl

end P2M_e7edc581

open P2M_e7edc581

theorem solution
    (nu : Real) (d : FixedData nu) (H : Real)
    (T : Fin d.m → Nat)
    (hT : ∀ i, InterpolationMatrix.rowWeights d.v0 d.base.theta
      (MatrixArithmetic.logWeights (finiteDenominators d)) i.succ ≤
      (T i : Real) * InterpolationMatrix.rowWeights d.v0 d.base.theta
        (MatrixArithmetic.logWeights (finiteDenominators d)) 0)
    (hmat : Function.Surjective
      (InterpolationMatrix.truncatedLogMatrix d.K d.w0 d.v0 d.base.theta
        (MatrixArithmetic.logWeights (finiteDenominators d)) H
        (MatrixArithmetic.rationalCenters (finiteNumerators d) (finiteDenominators d))
        T).mulVecLin) :
    ∃ F : (Row d H → Complex) →
        WeightedPolynomial d.w0 (MatrixArithmetic.logWeights (finiteDenominators d)) H,
      ∀ y : Row d H → Complex, packetMap d H (F y) = y := by
  classical
  set w := MatrixArithmetic.logWeights (finiteDenominators d) with hw
  set ws := InterpolationMatrix.rowWeights d.v0 d.base.theta w with hws
  set r := MatrixArithmetic.rationalCenters (finiteNumerators d) (finiteDenominators d) with hr
  have hwpos : ∀ i, 0 < w i := by
    intro i
    simp only [hw, MatrixArithmetic.logWeights]
    have hq : (2 : ℝ) ≤ (finiteDenominators d i : ℝ) := by
      have := (d.approximations i.val).1
      simp only [finiteDenominators]; exact_mod_cast this
    have hlog : 0 < Real.log (finiteDenominators d i : ℝ) := Real.log_pos (by linarith)
    exact_mod_cast Nat.ceil_pos.mpr hlog
  have hθ : (0 : ℝ) < d.base.theta := d.base.theta_pos
  have hv0 : (0 : ℝ) < d.v0 := d.v0_pos
  have hwspos : ∀ i, 0 < ws i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hws, InterpolationMatrix.rowWeights, hv0]
    · simp only [hws, InterpolationMatrix.rowWeights, Fin.cases_succ]
      exact div_pos (hwpos j) hθ
  let ev : (Fin (d.m + 1) → ℕ) → (Fin (d.m + 1) →₀ ℕ) := InterpolationMatrix.exponentVector
  let polyL : (Column d H → ℂ) →ₗ[ℂ] MvPolynomial (Fin (d.m + 1)) ℂ :=
    Fintype.linearCombination ℂ (fun c : Column d H => MvPolynomial.monomial (ev c.1) (1 : ℂ))
  let cj : Fin d.K → Fin d.m → ℂ := fun j i => ((j.val : ℕ) : ℂ) * r i
  let Pk : (Column d H → ℂ) →ₗ[ℂ] (Row d H → ℂ) :=
    LinearMap.pi (fun ρ : Row d H =>
      (MvPowerSeries.coeff (ev ρ.2.1)).comp ((formalJet (cj ρ.1)).toLinearMap.comp polyL))
  let M := (InterpolationMatrix.truncatedLogMatrix d.K d.w0 d.v0 d.base.theta w H r T).mulVecLin
  have hM : ∀ x ρ, M x ρ = MvPowerSeries.coeff (ev ρ.2.1) (JG T (cj ρ.1) (polyL x)) := by
    intro x ρ
    simp only [M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, polyL,
      Fintype.linearCombination_apply, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [mul_comm]
    congr 1
    exact entry_eq r T ρ.1.val ρ.2.1 c.1
  have hker : ∀ x, Pk x = 0 → M x = 0 := by
    intro x hx
    funext ρ
    rw [hM x ρ, ← subst_formalJet]
    apply subst_vanish ws (le_of_lt (hwspos 0)) T hT H
    · intro e he
      have hmem : (⇑e : Fin (d.m + 1) → ℕ) ∈ strictWeightedSimplex ws H := by
        unfold OAI.PiExponent.strictWeightedSimplex OAI.PiExponent.realWeightedSimplex
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
        have hsum : ∑ i, ws i * ((e i : ℕ) : ℝ) < H := he
        refine ⟨⟨fun i => ?_, le_of_lt hsum⟩, hsum⟩
        have hle : ws i * (e i : ℝ) ≤ ∑ j, ws j * (e j : ℝ) :=
          Finset.single_le_sum (f := fun j => ws j * (e j : ℝ))
            (fun j _ => mul_nonneg (le_of_lt (hwspos j)) (Nat.cast_nonneg _)) (Finset.mem_univ i)
        have h1 : (e i : ℝ) ≤ H / ws i := by
          rw [le_div_iff₀ (hwspos i)]; linarith
        exact Nat.lt_succ_of_le (Nat.le_floor h1)
      have h2 : MvPowerSeries.coeff (ev ⇑e) (formalJet (cj ρ.1) (polyL x)) = 0 :=
        congrFun hx (ρ.1, ⟨⇑e, hmem⟩)
      have h3 : ev ⇑e = e := Finsupp.equivFunOnFinite.symm_apply_apply e
      rwa [h3] at h2
    · have h := ρ.2.2
      unfold OAI.PiExponent.strictWeightedSimplex at h
      have := (Finset.mem_filter.mp h).2
      simpa [wt, ev, InterpolationMatrix.exponentVector] using this
  have hsurj : Function.Surjective Pk := by
    rw [← LinearMap.range_eq_top]
    have h1 : Module.finrank ℂ (LinearMap.range Pk) + Module.finrank ℂ (LinearMap.ker Pk) =
        Module.finrank ℂ (Column d H → ℂ) := LinearMap.finrank_range_add_finrank_ker Pk
    have h2 : Module.finrank ℂ (LinearMap.range M) + Module.finrank ℂ (LinearMap.ker M) =
        Module.finrank ℂ (Column d H → ℂ) := LinearMap.finrank_range_add_finrank_ker M
    have h3 : Module.finrank ℂ (LinearMap.ker Pk) ≤ Module.finrank ℂ (LinearMap.ker M) :=
      Submodule.finrank_mono (fun x hx => hker x hx)
    have h4 : LinearMap.range M = ⊤ := LinearMap.range_eq_top.mpr hmat
    have h4' : Module.finrank ℂ (LinearMap.range M) = Module.finrank ℂ (Row d H → ℂ) := by
      rw [h4]; exact finrank_top ℂ (Row d H → ℂ)
    have h5 : Module.finrank ℂ (LinearMap.range Pk) ≤ Module.finrank ℂ (Row d H → ℂ) :=
      Submodule.finrank_le (LinearMap.range Pk)
    apply Submodule.eq_top_of_finrank_eq
    omega
  choose g hg using hsurj
  have hsupp : ∀ x : Column d H → ℂ, ∀ a ∈ (polyL x).support,
      ∑ i, InterpolationMatrix.columnWeights d.w0 w i * (a i : ℝ) ≤ H := by
    intro x a ha
    have ha' : a ∈ (∑ c : Column d H, x c • MvPolynomial.monomial (ev c.1) (1 : ℂ)).support := ha
    have := MvPolynomial.support_sum ha'
    rw [Finset.mem_biUnion] at this
    obtain ⟨c, _, hc⟩ := this
    have hc2 := MvPolynomial.support_monomial_subset (MvPolynomial.support_smul hc)
    rw [Finset.mem_singleton] at hc2
    subst hc2
    have hcm := c.2
    unfold OAI.PiExponent.realWeightedSimplex at hcm
    have := (Finset.mem_filter.mp hcm).2
    simpa [ev, InterpolationMatrix.exponentVector] using this
  refine ⟨fun y => ⟨polyL (g y), hsupp (g y)⟩, fun y => ?_⟩
  funext ρ
  exact congrFun (hg y) ρ
