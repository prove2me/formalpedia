-- Prove2me | solution 1 for OAI.Computability.BorderVNP.Diagonal.eventually_reader_inputs
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T16:03:22.035221+00:00
-- url     : https://prove2.me/submissions/37ca2d1b-eccf-44b3-a9ae-a59425c5ad15

import Mathlib
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
-- OAI.Computability.VPVNP.LinearNormalizationTower
section

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

variable {K A I : Type*} [CommRing K] [CommRing A] [Algebra K A]

theorem integral_over_new_generators (B : Subalgebra K A) (g : I → A)
    (hgen : ∀ i, IsIntegral B (g i)) (a : A)
    (ha : IsIntegral (Algebra.adjoin K (Set.range g)) a) : IsIntegral B a := by
  let T := integralClosure B A
  have hle : Algebra.adjoin K (Set.range g) ≤ T.restrictScalars K :=
    Algebra.adjoin_le (by rintro x ⟨i, rfl⟩; exact hgen i)
  let f := Subalgebra.inclusion hle
  have h : IsIntegral T a :=
    RingHom.IsIntegralElem.of_comp (f := f.toRingHom) (g := algebraMap T A) ha
  exact isIntegral_trans (A := T) a h

end LinearNormalization

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MacaulayRows
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

variable {K : Type*} {t : ℕ} {ι : Type*}

/-- Each of the `t` exponents admits at most `D + 1` choices. -/
theorem card_boundedMonomial_le (t D : ℕ) :
    Fintype.card (BoundedMonomial t D) ≤ (D + 1) ^ t := by
  simpa using Fintype.card_le_of_injective (BoundedMonomial.encode (t := t) (D := D))
    BoundedMonomial.encode_injective

section

variable [CommSemiring K]

/-- The coefficient of a monomial multiple is the original coefficient with its
exponent shifted, or zero if one of the exponents is too small. -/
theorem macaulayMatrix_apply (F : ι → MvPolynomial (Fin t) K) {L D : ℕ}
    (r : ι × BoundedMonomial t L) (j : BoundedMonomial t D) :
    macaulayMatrix F L D r j =
      if r.2.val ≤ j.val then (F r.1).coeff (j.val - r.2.val) else 0 := by
  change (monomial r.2.val 1 * F r.1).coeff j.val = _
  simp [coeff_monomial_mul']

private theorem rowSpan_eq (F : ι → MvPolynomial (Fin t) K) (L D : ℕ) :
    Submodule.span K (Set.range (macaulayMatrix F L D).row) =
      (polynomialRows F L).map (coefficientRow D) := by
  rw [polynomialRows, Submodule.map_span, ← Set.range_comp]
  rfl

private theorem mul_mem_rows (F : ι → MvPolynomial (Fin t) K) {L : ℕ} (i : ι)
    (g : MvPolynomial (Fin t) K) (hg : g.totalDegree ≤ L) : g * F i ∈ polynomialRows F L := by
  have he : g * F i = ∑ a ∈ g.support, g.coeff a • (monomial a 1 * F i) := by
    conv_lhs => rw [g.as_sum, Finset.sum_mul]
    simp only [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  rw [he]
  exact Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ _ <|
    Submodule.subset_span ⟨(i, ⟨a, (le_totalDegree ha).trans hg⟩), rfl⟩

/-- Bounded multipliers express the coefficient row of a polynomial combination
in the span of the Macaulay rows, over any commutative semiring. -/
theorem coefficientRow_sum_mul_mem [Fintype ι] (F A : ι → MvPolynomial (Fin t) K)
    {L : ℕ} (D : ℕ) (hA : ∀ i, (A i).totalDegree ≤ L) :
    coefficientRow D (∑ i, A i * F i) ∈ Submodule.span K (Set.range (macaulayMatrix F L D).row) := by
  rw [rowSpan_eq]
  exact ⟨_, Submodule.sum_mem _ fun i _ ↦ mul_mem_rows F i _ (hA i), rfl⟩

end

variable [Field K]

private theorem eq_of_coefficientRow_eq {D : ℕ} {p q : MvPolynomial (Fin t) K}
    (hp : p.totalDegree ≤ D) (hq : q.totalDegree ≤ D)
    (he : coefficientRow D p = coefficientRow D q) : p = q := by
  ext a
  by_cases ha : a.sum (fun _ e ↦ e) ≤ D
  · exact congrFun he ⟨a, ha⟩
  · have hp' : a ∉ p.support := fun h ↦ ha ((le_totalDegree h).trans hp)
    have hq' : a ∉ q.support := fun h ↦ ha ((le_totalDegree h).trans hq)
    simp_all [mem_support_iff]

private theorem rows_degree_le (F : ι → MvPolynomial (Fin t) K) {d L : ℕ}
    (hF : ∀ i, (F i).totalDegree ≤ d) :
    polynomialRows F L ≤ restrictTotalDegree (Fin t) K (L + d) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨i, a⟩, rfl⟩
  apply (mem_restrictTotalDegree ..).mpr
  exact (totalDegree_mul _ _).trans (Nat.add_le_add
    ((totalDegree_monomial_le _ _).trans a.prop) (hF i))

/-- A coefficient row in the Macaulay row space vanishes at all common zeros of the
equations, including zeros in arbitrary extension fields. -/
theorem aeval_eq_zero_of_row_mem {E : Type*} [Field E] [Algebra K E]
    (F : ι → MvPolynomial (Fin t) K) {L d : ℕ} (hF : ∀ i, (F i).totalDegree ≤ d)
    (p : MvPolynomial (Fin t) K) (hp : p.totalDegree ≤ L + d)
    (hrow : coefficientRow (L + d) p ∈ Submodule.span K (Set.range (macaulayMatrix F L (L + d)).row))
    (x : Fin t → E) (hx : ∀ i, aeval x (F i) = 0) : aeval x p = 0 := by
  rw [rowSpan_eq] at hrow
  obtain ⟨q, hq, he⟩ := hrow
  have hdeg := (mem_restrictTotalDegree ..).mp (rows_degree_le F hF hq)
  have heq := eq_of_coefficientRow_eq hdeg hp he
  subst p
  have hker : polynomialRows F L ≤ LinearMap.ker (aeval x).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i, a⟩, rfl⟩
    change aeval x (monomial a.val 1 * F i) = 0
    simp [hx i]
  exact hker hq

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MacaulayRelations
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Membership of a row over the base field descends through any field extension.
Apply a base-linear retraction of the scalar inclusion to the coefficient equations. -/
theorem rowSpan_descent {I J : Type*} [Fintype I] (M : Matrix I J K) (v : J → K)
    (hv : (fun j ↦ algebraMap K E (v j)) ∈
      Submodule.span E (Set.range (M.map (algebraMap K E)).row)) :
    v ∈ Submodule.span K (Set.range M.row) := by
  let φ := Algebra.linearMap K E
  obtain ⟨ψ, hψ⟩ := φ.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K E).injective)
  have hfix (k : K) : ψ (algebraMap K E k) = k := DFunLike.congr_fun hψ k
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hv
  refine (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨fun i ↦ ψ (c i), ?_⟩
  ext j
  have hj : ∑ i, (M i j) • c i = algebraMap K E (v j) := by
    simpa [Algebra.smul_def, mul_comm, Matrix.row, Matrix.map_apply,
      Finset.sum_apply] using congrFun hc j
  simpa [Finset.sum_apply, mul_comm, Matrix.row, hfix] using congrArg ψ hj

variable {t : ℕ} {ι : Type*} [Fintype ι]

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ParseGrammar
section

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

namespace ParseGrammar

variable {R V H : Type*} {n : ℕ}

theorem split_degrees (d : Fin n) (b : Fin d.val) :
    ((leftDegree d b).val + 1) + ((rightDegree d b).val + 1) = d.val + 1 := by
  change b.val + 1 + (d.val - 1 - b.val + 1) = d.val + 1
  have := b.isLt
  omega

variable [Fintype V] [Fintype H] [CommSemiring R]

theorem eval_terminal (G : ParseGrammar R V H n) {d : Fin n} (hd : d.val = 0) (h : H) :
    G.eval d h = ∑ v, C (G.terminal h v) * X v := by
  rw [eval]; simp [hd]

theorem eval_binary (G : ParseGrammar R V H n) {d : Fin n} (hd : d.val ≠ 0) (h : H) :
    G.eval d h = ∑ b, ∑ i, ∑ j,
      C (G.binary d h b i j) * G.eval (leftDegree d b) i * G.eval (rightDegree d b) j := by
  rw [eval]; simp [hd]

/-- The recursive evaluation agrees with every state table that satisfies the grammar
equations, simultaneously for all states and positive degrees through `n`. -/
theorem eval_eq_of_recurrence (G : ParseGrammar R V H n) (f : Fin n → H → MvPolynomial V R)
    (hterminal : ∀ d h, d.val = 0 → f d h = ∑ v, C (G.terminal h v) * X v)
    (hbinary : ∀ d h, d.val ≠ 0 → f d h = ∑ b, ∑ i, ∑ j,
      C (G.binary d h b i j) * f (leftDegree d b) i * f (rightDegree d b) j)
    (d : Fin n) (h : H) : G.eval d h = f d h := by
  induction d using (measure (fun d : Fin n ↦ d.val)).wf.induction generalizing h with
  | h d ih =>
    by_cases hd : d.val = 0
    · rw [eval_terminal _ hd, hterminal _ _ hd]
    · rw [eval_binary _ hd, hbinary _ _ hd]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ih _ (leftDegree_lt d b) i, ih _ (rightDegree_lt d b) j]

variable (G : ParseGrammar R V H n)

/-- Expansion of the state polynomial as a sum over the actual ordered parse trees.
The multiplicative terminal monomial reads the leaves in their left-to-right order. -/
theorem eval_eq_sum (d : Fin n) (h : H) :
    G.eval d h = ∑ p : OrderedParse V H d.val,
      C (G.weight d h p) * (p.leaves.map (X (R := R))).prod := by
  classical
  apply G.eval_eq_of_recurrence
    (fun d h ↦ ∑ p : OrderedParse V H d.val, C (G.weight d h p) * (p.leaves.map X).prod)
  · rintro ⟨d, hd⟩ h rfl
    rw [← (OrderedParse.leafEquiv (V := V) (H := H)).symm.sum_comp]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    change C (G.weight ⟨0, hd⟩ h (.leaf v)) * (List.map X [v]).prod = _
    simp
  · rintro ⟨k, hk⟩ h hpos
    cases k with
    | zero => exact (hpos rfl).elim
    | succ k =>
      rw [← (OrderedParse.nodeEquiv (V := V) (H := H) k).symm.sum_comp]
      simp only [Fintype.sum_sigma, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      change C (G.weight ⟨k+1, hk⟩ h (.node b i j l r)) *
        (List.map X (l.leaves ++ r.leaves)).prod = _
      simp only [weight_node, map_mul, List.map_append, List.prod_append]
      ac_rfl

end ParseGrammar

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalAdvice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter

private theorem eventually_rpow_le_stretch {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) ^ a ≤ (2 : ℝ) ^ ((n : ℝ) ^ σ) := by
  have hs := (tendsto_rpow_atTop hσ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ho := ((isLittleO_rpow_exp_pos_mul_atTop (a / σ)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))).comp_tendsto hs).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [ho] with n hn
  change ‖((n : ℝ) ^ σ) ^ (a / σ)‖ ≤ 1 / 2 * ‖Real.exp (Real.log 2 * (n : ℝ) ^ σ)‖ at hn
  rw [← Real.rpow_mul (Nat.cast_nonneg _), show σ * (a / σ) = a by field_simp,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    at hn
  linarith

private theorem clog_stretch_le {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 ≤ ρ) :
    ∀ᶠ n : ℕ in atTop, Nat.clog 2 (stretch ρ n + 1) ≤ stretch σ n := by
  filter_upwards [eventually_rpow_le_stretch hσ ρ, eventually_ge_atTop 1] with n hn hnpos
  have hone := Real.one_le_rpow (show 1 ≤ (n : ℝ) by exact_mod_cast hnpos) hρ
  have hf := Nat.lt_floor_add_one ((2 : ℝ) ^ ((n : ℝ) ^ σ))
  change _ < (stretch σ n : ℝ) + 1 at hf
  have hexp : (n : ℝ) ^ ρ ≤ (stretch σ n : ℝ) := by
    linarith
  have hlt : (n : ℝ) ^ ρ < (stretch σ n : ℝ) := by
    by_cases heq : (n : ℝ) ^ ρ = 1
    · have h : 2 ≤ (2 : ℝ) ^ ((n : ℝ) ^ σ) := by linarith
      have hh : 2 ≤ stretch σ n := Nat.le_floor h
      rw [heq]
      exact_mod_cast (by omega : 1 < stretch σ n)
    · linarith
  have hb := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
  rw [Real.rpow_natCast] at hb
  have hlo := Nat.floor_le (by positivity : 0 ≤ (2 : ℝ) ^ ((n : ℝ) ^ ρ))
  change (stretch ρ n : ℝ) ≤ _ at hlo
  have hlt' : stretch ρ n < 2 ^ stretch σ n := by exact_mod_cast hlo.trans_lt hb
  exact Nat.clog_le_of_le_pow hlt'

/-- A single threshold in `n` suffices for all sufficiently small quantities
with a *fixed* polynomial bound in `M`, including their constant factors.
The coefficients and exponents of the polynomial may depend on the chosen
shortening, field characteristic, and fixed algorithm. -/
theorem advice_polynomial_lt_batch {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ) (A d : ℕ) :
    ∀ᶠ n : ℕ in atTop, A * adviceScale σ ρ n ^ d < stretch ρ n := by
  have hgap := (tendsto_rpow_atTop (sub_pos.mpr hσρ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  let K : ℕ := A * 3 ^ d + 2
  filter_upwards [clog_stretch_le hσ (hσ.trans hσρ).le, eventually_rpow_le_stretch hσ 1,
    hgap.eventually_ge_atTop (d + (K : ℝ) + 1), eventually_ge_atTop 1] with n hlog hn hgap hnpos
  rw [Real.rpow_one] at hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hnpos
  have hpos := zero_lt_one.trans_le hn'
  let x : ℝ := (n : ℝ) ^ σ
  have hx : 1 ≤ x := Real.one_le_rpow hn' hσ.le
  have hm : (adviceScale σ ρ n : ℝ) ≤ 3 * 2 ^ x := by
    have hb := Nat.floor_le (by positivity : 0 ≤ (2 : ℝ) ^ ((n : ℝ) ^ σ))
    have hb' : (stretch σ n : ℝ) ≤ 2 ^ x := hb
    have hl' : (Nat.clog 2 (stretch ρ n + 1) : ℝ) ≤ stretch σ n := by exact_mod_cast hlog
    simp only [adviceScale, Nat.cast_add]
    change 2 * (n : ℝ) ≤ 2 ^ x at hn
    linarith
  have hKnat : K ≤ 2 ^ K := (Nat.lt_pow_self (by decide : 1 < 2)).le
  have hK : (K : ℝ) ≤ (2 : ℝ) ^ (K : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hKnat
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hdom : x * d + K ≤ (n : ℝ) ^ ρ := by
    have hg := mul_le_mul_of_nonneg_right hgap hxpos.le
    change (_ : ℝ) * x ≤ (n : ℝ) ^ (ρ - σ) * (n : ℝ)^σ at hg
    rw [← Real.rpow_add hpos, sub_add_cancel] at hg
    have hKx := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg K)
    nlinarith
  have hbig : (A : ℝ) * (adviceScale σ ρ n : ℝ) ^ d + 1 < (2 : ℝ) ^ ((n : ℝ) ^ ρ) := by
    let y : ℝ := 2 ^ (x * d)
    have hy : 1 ≤ y := Real.one_le_rpow (by norm_num) (by positivity)
    have hpd := pow_le_pow_left₀ (Nat.cast_nonneg _) hm d
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ)^x) d, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)] at hpd
    have hp := mul_le_mul_of_nonneg_left hpd (Nat.cast_nonneg A)
    calc
      _ < (K : ℝ) * y := by
        change (A : ℝ) * _ ≤ (A : ℝ) * (3 ^ d * y) at hp
        simp only [K, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        nlinarith
      _ ≤ (2 : ℝ) ^ (K : ℝ) * y := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = (2 : ℝ) ^ (x * d + K) := by rw [Real.rpow_add (by norm_num)]; dsimp [y]; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hdom
  exact Nat.succ_le_iff.mp (Nat.le_floor (by push_cast; linarith : ((A * adviceScale σ ρ n ^ d + 1 : ℕ) : ℝ) ≤ _))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.LinearNormalizationLine
section

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

variable {I E A : Type*} [CommSemiring E] [CommSemiring A] [Algebra E A]

private theorem top_product (s : Finset I) (f : I → Polynomial A) (d : I → ℕ)
    (hd : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i ∧
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hds, hcs⟩ := ih (fun j hj => hd j (Finset.mem_insert_of_mem hj))
    have hdi := hd i (Finset.mem_insert_self i s)
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdi hds),
      (Polynomial.coeff_mul_add_eq_of_natDegree_le hdi hds).trans (congrArg (_ * ·) hcs)⟩

private theorem line_monomial (e : I →₀ ℕ) (r : E) (h : I → A) (v : I → E) :
    (line (MvPolynomial.monomial e r) h v).natDegree ≤ e.degree ∧
    (line (MvPolynomial.monomial e r) h v).coeff e.degree =
      algebraMap E A (MvPolynomial.eval v (MvPolynomial.monomial e r)) := by
  let f (i : I) := Polynomial.C (h i) + Polynomial.C (algebraMap E A (v i)) * Polynomial.X
  have hf (i : I) : (f i).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  have hc (i : I) : (f i).coeff 1 = algebraMap E A (v i) := by simp [f]
  have hfd (i : I) : (f i ^ e i).natDegree ≤ e i := by
    simpa using Polynomial.natDegree_pow_le_of_le (e i) (hf i)
  have hfc (i : I) : (f i ^ e i).coeff (e i) = algebraMap E A (v i) ^ e i := by
    simpa [hc] using Polynomial.coeff_pow_of_natDegree_le (m := e i) (hf i)
  obtain ⟨hdeg, hcoeff⟩ := top_product e.support (fun i => f i ^ e i) e (fun i _ => hfd i)
  simp only [line, MvPolynomial.aeval_monomial, Polynomial.algebraMap_apply, Finsupp.prod,
    Finsupp.degree_apply, MvPolynomial.eval_monomial, map_mul, map_prod, map_pow]
  exact ⟨(Polynomial.natDegree_C_mul_le _ _).trans hdeg,
    by rw [Polynomial.coeff_C_mul, hcoeff]; simp_rw [hfc]⟩

private theorem line_eq_sum (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    line p h v = ∑ e ∈ p.support, line (MvPolynomial.monomial e (p.coeff e)) h v := by
  unfold line
  conv_lhs => rw [p.as_sum, map_sum]

/-- Restriction to an affine line cannot increase the total degree. -/
theorem natDegree_line_le (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    (line p h v).natDegree ≤ p.totalDegree := by
  rw [line_eq_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he =>
    (line_monomial e _ h v).1.trans (MvPolynomial.le_totalDegree he)

/-- Only the top homogeneous component contributes to the coefficient of the
highest possible power of the line parameter. -/
theorem coeff_line_totalDegree (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    (line p h v).coeff p.totalDegree =
      algebraMap E A (MvPolynomial.eval v (MvPolynomial.homogeneousComponent p.totalDegree p)) := by
  classical
  rw [line_eq_sum, Polynomial.finsetSum_coeff, MvPolynomial.homogeneousComponent_apply,
    map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he => ?_
  by_cases hd : e.degree = p.totalDegree
  · simpa only [hd, ite_true] using (line_monomial e (p.coeff e) h v).2
  · rw [ite_eq_right hd]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((line_monomial e _ h v).1.trans_lt
      (lt_of_le_of_ne (MvPolynomial.le_totalDegree he) hd))

end LinearNormalization

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.LinearNormalizationRoot
section

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

variable {K B A I : Type*} [Field K] [CommRing B] [Nontrivial B] [Algebra K B]
    [CommRing A] [Algebra B A]

theorem isIntegral_of_line_root (p : MvPolynomial I K) (h : I → B) (v : I → K) (x : A)
    (ht : MvPolynomial.eval v (MvPolynomial.homogeneousComponent p.totalDegree p) ≠ 0)
    (hx : Polynomial.aeval x (line p h v) = 0) : IsIntegral B x := by
  have htop : IsUnit ((line p h v).coeff p.totalDegree) := by
    rw [coeff_line_totalDegree]
    exact ht.isUnit.map (algebraMap K B)
  have hdegree := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_line_le p h v) htop.ne_zero
  have hu : IsUnit (line p h v).leadingCoeff := by simpa [Polynomial.leadingCoeff, hdegree] using htop
  refine ⟨hu.unit⁻¹.val • line p h v, Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hu, ?_⟩
  change Polynomial.aeval x (hu.unit⁻¹.val • line p h v) = 0
  rw [map_smul, hx, smul_zero]

end LinearNormalization

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.LinearNormalizationDirection
section

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

open MvPolynomial

/-- A monomial of maximal degree survives in the top homogeneous component. -/
theorem topComponent_ne_zero {σ R : Type*} [CommSemiring R] {p : MvPolynomial σ R}
    (hp : p ≠ 0) : homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  obtain ⟨d, hd, hdeg⟩ :=
    p.support.exists_mem_eq_sup (support_nonempty.mpr hp) (fun d => d.degree)
  change p.totalDegree = d.degree at hdeg
  intro h
  apply mem_support_iff.mp hd
  simpa [coeff_homogeneousComponent, hdeg.symm] using
    congrArg (fun q : MvPolynomial σ R => q.coeff d) h

/-- Choose a direction avoiding both the coordinate hyperplane and the zero set
of the highest homogeneous part. -/
theorem exists_direction {K : Type*} [Field K] [Infinite K] {n : ℕ}
    {p : MvPolynomial (Fin (n + 1)) K} (hp : p ≠ 0) :
    ∃ v : Fin (n + 1) → K, v 0 ≠ 0 ∧ eval v (homogeneousComponent p.totalDegree p) ≠ 0 := by
  classical
  by_contra! h
  apply mul_ne_zero (X_ne_zero (R := K) (0 : Fin (n + 1))) (topComponent_ne_zero hp)
  apply MvPolynomial.funext
  intro v
  by_cases hv : v 0 = 0
  · simp [hv]
  · simp [h v hv]

end LinearNormalization

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.LinearNormalizationStep
section

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

open MvPolynomial

private theorem aeval_line {K B A I : Type*} [CommSemiring K] [CommSemiring B] [CommSemiring A]
    [Algebra K B] [Algebra K A] [Algebra B A] [IsScalarTower K B A]
    (p : MvPolynomial I K) (h : I → B) (v : I → K) (x : A) :
    Polynomial.aeval x (line p h v) =
      aeval (fun i => algebraMap B A (h i) + v i • x) p := by
  let f : Polynomial B →ₐ[K] A := (Polynomial.aeval x).restrictScalars K
  change f (aeval _ p) = _
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun z : I → A => aeval z p)
  funext i
  simp [f, Algebra.smul_def, ← IsScalarTower.algebraMap_apply K B A]

/-- A nontrivial polynomial relation permits removing one generator by a linear
change of coordinates, with an integral extension of the resulting algebra. -/
theorem exists_integral_shear {K A : Type*} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    {n : ℕ} (g : Fin (n + 1) → A)
    (hg : ¬ Function.Injective (aeval g : MvPolynomial (Fin (n + 1)) K →ₐ[K] A)) :
    ∃ v : Fin n → K, ∀ i : Fin (n + 1),
      IsIntegral (Algebra.adjoin K (Set.range (fun j : Fin n => g j.succ - v j • g 0))) (g i) := by
  classical
  rcases subsingleton_or_nontrivial A with hs | hs
  · refine ⟨0, fun i => ?_⟩
    rw [Subsingleton.elim (g i) 0]
    exact isIntegral_zero
  rw [injective_iff_map_eq_zero] at hg
  push Not at hg
  obtain ⟨p, hp, hne⟩ := hg
  obtain ⟨v, hv, htop⟩ := exists_direction hne
  let w (j : Fin n) := v j.succ * (v 0)⁻¹
  let sh (j : Fin n) := g j.succ - w j • g 0
  let B := Algebra.adjoin K (Set.range sh)
  let h : Fin (n + 1) → B :=
    Fin.cons 0 (fun j => ⟨sh j, Algebra.subset_adjoin ⟨j, rfl⟩⟩)
  let x := (v 0)⁻¹ • g 0
  have coords (i : Fin (n + 1)) : algebraMap B A (h i) + v i • x = g i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change (0 : A) + v 0 • ((v 0)⁻¹ • g 0) = g 0
      simp [smul_smul, hv]
    · change sh j + v j.succ • ((v 0)⁻¹ • g 0) = g j.succ
      simp [sh, w, smul_smul]
  have hroot : Polynomial.aeval x (line p h v) = 0 := by
    rw [aeval_line, funext coords]
    exact hp
  have hx : IsIntegral B x := isIntegral_of_line_root p h v x htop hroot
  refine ⟨w, fun i => ?_⟩
  change IsIntegral B (g i)
  rw [← coords i]
  exact isIntegral_algebraMap.add (hx.smul (v i))

end LinearNormalization

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.LinearNormalizationDimension
section

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

/-- Integrality of an algebra homomorphism makes each target element integral
over its image subalgebra. -/
theorem isIntegral_range {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (hf : f.IsIntegral)
    (p : B) : IsIntegral f.range p :=
  RingHom.IsIntegralElem.of_comp
    (f := f.rangeRestrict.toRingHom) (g := algebraMap f.range B) (hf p)

/-- Integrality over the image characterizes an integral homomorphism. -/
theorem isIntegral_iff_range {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) :
    f.IsIntegral ↔ ∀ p : B, IsIntegral f.range p := by
  refine ⟨isIntegral_range f, fun h ↦ ?_⟩
  exact RingHom.IsIntegral.trans f.rangeRestrict.toRingHom (algebraMap f.range B)
    (RingHom.isIntegral_of_surjective _ f.rangeRestrict_surjective) h

/-- The image of the source variables is a transcendence basis of the target,
so the two polynomial rings have the same number of variables. -/
theorem numVars_eq_of_integral_injective {K : Type*} [Field K] {s m : ℕ}
    (f : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin m) K)
    (hf : Function.Injective f) (hi : f.IsIntegral) : s = m := by
  let P := MvPolynomial (Fin s) K
  let Q := MvPolynomial (Fin m) K
  let : Algebra P Q := f.toRingHom.toAlgebra
  let : IsScalarTower K P Q := .of_algebraMap_eq fun k ↦ (f.commutes k).symm
  let : FaithfulSMul P Q := (faithfulSMul_iff_algebraMap_injective P Q).mpr hf
  let : Algebra.IsIntegral P Q := ⟨hi⟩
  have h := (IsTranscendenceBasis.mvPolynomial (Fin s) K).algebraMap_comp (A := Q)
  simpa using h.cardinalMk_eq (IsTranscendenceBasis.mvPolynomial (Fin m) K)

end LinearNormalization

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.LinearNormalization
section

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

open MvPolynomial

variable {K A : Type*} [Field K] [Infinite K] [CommRing A] [Nontrivial A] [Algebra K A]

/-- Linear normalization for a tuple whose generated subalgebra has an integral
extension to the whole ambient algebra. -/
theorem exists_of_integral_adjoin {n : ℕ} (g : Fin n → A)
    (hg : ∀ a : A, IsIntegral (Algebra.adjoin K (Set.range g)) a) :
    ∃ (s : ℕ) (Q : Fin s → A),
      (∀ j, Q j ∈ Submodule.span K (Set.range g)) ∧
      Function.Injective (aeval Q : MvPolynomial (Fin s) K →ₐ[K] A) ∧
      ∀ a : A, IsIntegral (Algebra.adjoin K (Set.range Q)) a := by
  induction n with
  | zero =>
    refine ⟨0, g, fun j => j.elim0, ?_, hg⟩
    intro p q he
    rw [eq_C_of_isEmpty p, eq_C_of_isEmpty q] at he ⊢
    exact congrArg C ((algebraMap K A).injective (by simpa only [aeval_C] using he))
  | succ n ih =>
    by_cases hi : Function.Injective (aeval g : MvPolynomial (Fin (n + 1)) K →ₐ[K] A)
    · exact ⟨n + 1, g, fun j => Submodule.subset_span ⟨j, rfl⟩, hi, hg⟩
    obtain ⟨v, hv⟩ := exists_integral_shear g hi
    let g' (j : Fin n) := g j.succ - v j • g 0
    obtain ⟨s, Q, hQ, hinj, hint⟩ := ih g' (fun a =>
      integral_over_new_generators (Algebra.adjoin K (Set.range g')) g hv a (hg a))
    refine ⟨s, Q, fun j => ?_, hinj, hint⟩
    have hle : Submodule.span K (Set.range g') ≤ Submodule.span K (Set.range g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨i.succ, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    exact hle (hQ j)

/-- An explicitly generated polynomial algebra in `m` variables has an integral
normalization by exactly `m` linear combinations of the given generators. -/
theorem exists_linear_normalization {m : ℕ} {I : Type*} [Fintype I]
    (g : I → MvPolynomial (Fin m) K) (hg : Algebra.adjoin K (Set.range g) = ⊤) :
    ∃ Q : Fin m → MvPolynomial (Fin m) K,
      (∀ j, Q j ∈ Submodule.span K (Set.range g)) ∧
      Function.Injective (aeval Q : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K) ∧
      ∀ p : MvPolynomial (Fin m) K, IsIntegral (aeval Q : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K).range p := by
  let g' := g ∘ (Fintype.equivFin I).symm
  have hr : Set.range g' = Set.range g := (Fintype.equivFin I).symm.surjective.range_comp g
  have hgi (p : MvPolynomial (Fin m) K) : IsIntegral (Algebra.adjoin K (Set.range g')) p := by
    let t : Algebra.adjoin K (Set.range g') := ⟨p, by rw [hr, hg]; trivial⟩
    exact isIntegral_algebraMap (x := t)
  obtain ⟨s, Q, hspan, hinj, hint⟩ := exists_of_integral_adjoin g' hgi
  let f : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin m) K := aeval Q
  have h : ∀ p : MvPolynomial (Fin m) K, IsIntegral f.range p := by
    have hrange : Algebra.adjoin K (Set.range Q) = f.range := Algebra.adjoin_range_eq_range_aeval K Q
    exact hrange ▸ hint
  have hsm := numVars_eq_of_integral_injective f hinj ((isIntegral_iff_range f).2 h)
  subst s
  exact ⟨Q, fun j => hr ▸ hspan j, hinj, h⟩

end LinearNormalization

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.PerronSimplex
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

/-- There are strictly more input monomials in the two blocks than there are
output monomials of the possible substituted degrees. -/
theorem perron_simplex_card_lt (m D : ℕ) :
    Fintype.card (Simplex m (perronSimplexBound m D * D)) <
      Fintype.card (Fin (perronRadius m D + 1) × Simplex m (perronRadius m D)) := by
  let B := perronRadius m D
  let q := 2 * (D + 1)
  have hq : 0 < q := Nat.mul_pos Nat.zero_lt_two (Nat.succ_pos D)
  have hd : perronSimplexBound m D * D ≤ B * q := by
    change 2 * B * D ≤ B * (2 * (D + 1))
    rw [Nat.mul_comm 2 B, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have hle := Fintype.card_le_of_embedding (divideSimplex (m := m) hq hd)
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hle ⊢
  change _ ≤ Fintype.card (Simplex m B) * B at hle
  have : Nonempty (Simplex m B) := ⟨⟨fun _ ↦ 0, by simp⟩⟩
  exact hle.trans_lt (by rw [Nat.mul_comm]; exact
    Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self B) Fintype.card_pos)

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.PerronRelation
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

variable {E : Type*} [Field E]

private theorem relation_of_count {X Y I J : Type*}
    [Fintype X] [Fintype I] [Fintype J] (g : X → MvPolynomial Y E)
    {D b : ℕ} (hg : ∀ i, (g i).totalDegree ≤ D)
    (s : I → X →₀ ℕ) (hinj : Function.Injective s)
    (hdeg : ∀ i, ∑ x, s i x ≤ b) (t : J → Y →₀ ℕ)
    (hcovers : ∀ d : Y →₀ ℕ, d.sum (fun _ n => n) ≤ b * D → ∃ j, t j = d)
    (hcard : Fintype.card J < Fintype.card I) :
    ∃ W : MvPolynomial X E, W ≠ 0 ∧ W.totalDegree ≤ b ∧ aeval g W = 0 := by
  classical
  let image (i : I) : MvPolynomial Y E := ∏ x, g x ^ s i x
  have image_deg (i : I) : (image i).totalDegree ≤ b * D := calc
    _ ≤ ∑ x, (g x ^ s i x).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ x, s i x * D := Finset.sum_le_sum fun x _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg x))
    _ ≤ b * D := by rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ (hdeg i)
  let vectors (i : I) (j : J) := (image i).coeff (t j)
  have hdep : ¬ LinearIndependent E vectors := by
    intro h
    exact hcard.not_ge (by simpa only [Module.finrank_pi] using h.fintype_card_le_finrank)
  obtain ⟨a, ha, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let W : MvPolynomial X E := ∑ u, monomial (s u) (a u)
  have nonzero : W ≠ 0 := by
    intro hz
    have h := congrArg (fun p : MvPolynomial X E => p.coeff (s i)) hz
    exact hi (by simpa [W, coeff_sum, coeff_monomial, hinj.eq_iff] using h)
  refine ⟨W, nonzero, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro u _
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact hdeg u
  · have him : aeval g W = ∑ u, a u • image u := by
      simp only [W, map_sum, aeval_monomial, smul_eq_C_mul, algebraMap_eq]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finsupp.prod_fintype _ _ (by simp)]
    rw [him]
    let p := ∑ u, a u • image u
    change p = 0
    have hp : p.totalDegree ≤ b * D := totalDegree_finsetSum_le fun u _ =>
      (totalDegree_smul_le (a u) (image u)).trans (image_deg u)
    apply MvPolynomial.ext
    intro d
    by_cases hmem : d ∈ p.support
    · obtain ⟨j, rfl⟩ := hcovers d ((le_totalDegree hmem).trans hp)
      simpa [p, vectors, coeff_sum, coeff_smul, Finset.sum_apply] using congrFun ha j
    · simpa using not_ne_iff.mp (mt mem_support_iff.mpr hmem)

private theorem sourceDegree_injective {m b : ℕ} :
    Function.Injective (sourceDegree (m := m) (b := b)) := by
  intro u v h
  apply Prod.ext
  · exact Fin.ext (DFunLike.congr_fun h 0)
  · apply Subtype.ext
    funext i
    exact Fin.ext (DFunLike.congr_fun h i.succ)

private theorem sum_sourceDegree_le {m b : ℕ} (u : Fin (b + 1) × Simplex m b) :
    ∑ x, sourceDegree u x ≤ 2 * b := by
  rw [Fin.sum_univ_succ, two_mul]
  exact Nat.add_le_add (Nat.le_of_lt_succ u.1.isLt) u.2.property

private theorem targetDegree_covers {m T : ℕ} (d : Fin m →₀ ℕ)
    (h : d.sum (fun _ n => n) ≤ T) : ∃ v : Simplex m T, targetDegree v = d := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  have hb (i : Fin m) : d i ≤ T :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)).trans h
  refine ⟨⟨fun i => ⟨d i, Nat.lt_succ_of_le (hb i)⟩, h⟩, ?_⟩
  ext i
  rfl

/-- Any `m + 1` polynomials of degree at most `D` in `m` variables satisfy a
nonzero formal polynomial relation of total degree at most `2 * (2 * (D + 1)) ^ m`. -/
theorem perron_relation {m D : ℕ} (g : Fin (m + 1) → MvPolynomial (Fin m) E)
    (hg : ∀ i, (g i).totalDegree ≤ D) :
    ∃ W : MvPolynomial (Fin (m + 1)) E,
      W ≠ 0 ∧ W.totalDegree ≤ perronSimplexBound m D ∧ aeval g W = 0 :=
  relation_of_count g hg (sourceDegree (b := perronRadius m D)) sourceDegree_injective
    sum_sourceDegree_le targetDegree targetDegree_covers (perron_simplex_card_lt m D)

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RankMinors
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RankQuery

open Set
open Set.powersetCard
open VPVNP.Crossing

variable {K : Type*} [Field K] {n m q : ℕ}

private theorem det_submatrix_ne_zero_iff (M : Matrix (Fin n) (Fin m) K)
    (hq : M.rank = q) (rows : Fin q → Fin n) (cols : Fin q → Fin m) :
    (M.submatrix rows cols).det ≠ 0 ↔
      LinearIndependent K (M.row ∘ rows) ∧ LinearIndependent K (M.col ∘ cols) := by
  let restrict := LinearMap.funLeft K K cols
  constructor
  · intro h
    exact ⟨LinearIndependent.of_comp restrict (Matrix.linearIndependent_rows_of_det_ne_zero h),
      LinearIndependent.of_comp (LinearMap.funLeft K K rows)
        (Matrix.linearIndependent_cols_of_det_ne_zero h)⟩
  · rintro ⟨hrows, hcols⟩
    -- The selected rows span the whole row space before restriction to the columns.
    have hspan : Submodule.span K (range (M.row ∘ rows)) = Submodule.span K (range M.row) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_mono (range_comp_subset_range ..)
      · rw [← M.rank_eq_finrank_span_row, hq]
        simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hrows).symm
    -- Restricting both equal spaces to the selected columns preserves equality.
    have hrank : (M.submatrix rows cols).rank = (M.submatrix id cols).rank := by
      rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
      have hs := congrArg (Submodule.map restrict) hspan
      rw [Submodule.map_span, Submodule.map_span, ← range_comp, ← range_comp] at hs
      exact congrArg (fun S : Submodule K (Fin q → K) => Module.finrank K S) hs
    have hfull : (M.submatrix rows cols).rank = Fintype.card (Fin q) := by
      rw [hrank, Matrix.rank_eq_finrank_span_cols]
      exact (linearIndependent_iff_card_eq_finrank_span.mp hcols).symm
    have h : LinearIndependent K (M.submatrix rows cols).row := by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      exact hfull.symm.trans (Matrix.rank_eq_finrank_span_row _)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero

/-- At the rank of the matrix, the nonzero minors are precisely the pairs of
independent row and column selections. -/
theorem compound_ne_zero_iff (M : Matrix (Fin n) (Fin m) K) (hq : M.rank = q)
    (I : powersetCard (Fin n) q) (J : powersetCard (Fin m) q) :
    compound q M I J ≠ 0 ↔
      LinearIndependent K (fun i : I.val => M.row i.val) ∧
      LinearIndependent K (fun j : J.val => M.col j.val) := by
  rw [compound, det_submatrix_ne_zero_iff M hq]
  apply and_congr
  · exact linearIndependent_equiv (R := K) (f := fun i : I.val => M.row i.val)
      (orderIsoOfFin I).toEquiv
  · exact linearIndependent_equiv (R := K) (f := fun j : J.val => M.col j.val)
      (orderIsoOfFin J).toEquiv

/-- Every minor of order strictly greater than the matrix rank vanishes. -/
theorem compound_eq_zero_of_rank_lt (M : Matrix (Fin n) (Fin m) K) (hq : M.rank < q)
    (I : powersetCard (Fin n) q) (J : powersetCard (Fin m) q) : compound q M I J = 0 := by
  by_contra h
  let rows := ofFinEmbEquiv.symm I
  let cols := ofFinEmbEquiv.symm J
  have hrank : (M.submatrix rows cols).rank = Fintype.card (Fin q) :=
    (Matrix.linearIndependent_rows_of_det_ne_zero
    (show (M.submatrix rows cols).det ≠ 0 from h)).rank_matrix
  have hle := M.rank_submatrix_le rows cols
  rw [hrank, Fintype.card_fin] at hle
  exact hq.not_ge hle

end RankQuery

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchGridExtension
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

variable (E₀ K : Type*) [Field E₀] [Fintype E₀] [Field K] [Algebra E₀ K]

/-- Membership in the grid extension is tested by a single Frobenius equation. -/
theorem mem_gridExtension {m : ℕ} (x : K) :
    x ∈ gridExtension E₀ K m ↔ x ^ (Fintype.card E₀ ^ m) = x := by
  change (FiniteField.frobeniusAlgHom E₀ K ^ m) x = x ↔ _
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

/-- There are exactly `|E₀|^m` elements in the fixed field for `m > 0`. -/
theorem card_gridExtension [IsAlgClosed K] {m : ℕ} (hm : m ≠ 0) :
    Nat.card (gridExtension E₀ K m) = Fintype.card E₀ ^ m := by
  classical
  let g := (Polynomial.X ^ (Fintype.card E₀ ^ m) - Polynomial.X : Polynomial E₀)
  have hne : g ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero E₀ hm Fintype.one_lt_card
  obtain ⟨p, hp, k, _, hcard⟩ := FiniteField.card' E₀
  let := hp
  have hdiv : p ∣ Fintype.card E₀ ^ m := by
    rw [hcard, ← pow_mul]
    exact dvd_pow_self _ (Nat.mul_ne_zero k.pos.ne' hm)
  have hroots : Fintype.card (g.rootSet K) = Fintype.card E₀ ^ m := by
    rw [Polynomial.card_rootSet_eq_natDegree (galois_poly_separable p _ hdiv)
      (IsAlgClosed.splits _)]
    exact FiniteField.X_pow_card_pow_sub_X_natDegree_eq E₀ hm Fintype.one_lt_card
  have hset : (↑(gridExtension E₀ K m) : Set K) = g.rootSet K := by
    ext x
    rw [SetLike.mem_coe, mem_gridExtension, Polynomial.mem_rootSet_of_ne hne]
    simp [g, sub_eq_zero]
  calc
    Nat.card (gridExtension E₀ K m) = Nat.card (g.rootSet K) := by
      change Nat.card (↑(gridExtension E₀ K m) : Set K) = _
      rw [hset]
    _ = _ := (Nat.card_eq_fintype_card).trans hroots

/-- A finite extension inside the ambient closure whose size exceeds the degree budget.
Its size increases by at most one factor of `|E₀|` beyond that budget. -/
theorem exists_gridExtension [IsAlgClosed K] (D : ℕ) :
    ∃ E : IntermediateField E₀ K, Finite E ∧
      D < Nat.card E ∧ Nat.card E ≤ Fintype.card E₀ * max D 1 := by
  let q := Fintype.card E₀
  let m := Nat.log q D + 1
  let E := gridExtension E₀ K m
  have hc : Nat.card E = q ^ m := card_gridExtension E₀ K (Nat.succ_ne_zero _)
  have hd : D < q ^ m := Nat.lt_pow_succ_log_self Fintype.one_lt_card D
  refine ⟨E, (Nat.card_pos_iff.mp (hc ▸ Nat.zero_lt_of_lt hd)).2, hc ▸ hd, ?_⟩
  rw [hc, show m = Nat.log q D + 1 from rfl, pow_succ', ← show Fintype.card E₀ = q from rfl]
  gcongr
  rcases D with _ | d
  · simp
  · exact (Nat.pow_log_le_self q (Nat.succ_ne_zero _)).trans (le_max_left ..)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.GradedComponents
section

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {σ R : Type*} [CommSemiring R]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The degree-`d` component of a product uses precisely the degree splits `i + j = d`. -/
theorem homogeneousComponent_mul (d : ℕ) (p q : MvPolynomial σ R) :
    homogeneousComponent d (p * q) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal d,
      homogeneousComponent ij.1 p * homogeneousComponent ij.2 q := by
  classical
  let A := homogeneousSubmodule σ R
  have component (p : MvPolynomial σ R) (i : ℕ) :
      (DirectSum.decompose A p i : MvPolynomial σ R) = homogeneousComponent i p :=
    decomposition.decompose'_apply p i
  simp_rw [← component]
  rw [DirectSum.decompose_mul, DirectSum.coe_mul_apply]
  apply Finset.sum_subset
  · intro ij hij
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (Finset.mem_filter.mp hij).2
  · intro ij hsum hout
    have h : ij.1 ∉ (DirectSum.decompose A p).support ∨
        ij.2 ∉ (DirectSum.decompose A q).support := by
      by_contra! hin
      exact hout (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hin,
        Finset.HasAntidiagonal.mem_antidiagonal.mp hsum⟩)
    rcases h with h | h <;> simp [DFinsupp.notMem_support_iff.mp h]

/-- The linear component is the linear combination of the individual variables with
coefficients given by their degree-one monomials. -/
theorem homogeneousComponent_one_eq_sum [Fintype σ] (p : MvPolynomial σ R) :
    homogeneousComponent 1 p = ∑ x, C (p.coeff (Finsupp.single x 1)) * X x := by
  classical
  ext1 m
  rw [coeff_homogeneousComponent, coeff_sum]
  by_cases h : m.degree = 1
  · have hc : (Finsupp.toMultiset m).card = 1 := by rw [Finsupp.card_toMultiset]; exact h
    obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hc
    have hm : m = Finsupp.single x 1 := by
      simpa using congrArg Multiset.toFinsupp hx
    subst m
    simp [coeff_X, Finsupp.single_left_inj one_ne_zero]
  · have hx (x : σ) : Finsupp.single x 1 ≠ m := by
      rintro rfl
      exact h (Finsupp.degree_single _ _)
    simp [h, coeff_X, hx]

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.GreedyBasis
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RankQuery

open scoped BigOperators

private theorem prefix_weight_balance {n : ℕ} (s : Finset (Fin n)) :
    (∑ i ∈ s, (i.val + 1)) + (∑ j : Fin n, (s.filter (· ≤ j)).card) =
      s.card * (n + 1) := by
  classical
  have hcount (i : Fin n) : (∑ j : Fin n, if i ≤ j then 1 else 0) = n - i.val := by
    rw [← Finset.card_filter]
    have h : Finset.univ.filter (fun j : Fin n => i ≤ j) = Finset.Ici i := by ext; simp
    rw [h, Fin.card_Ici]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm (s := Finset.univ) (t := s)]
  simp_rw [hcount]
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _i ∈ s, (n + 1) := Finset.sum_congr rfl fun i _ => by have := i.isLt; omega
    _ = _ := by simp

private theorem eq_of_prefix_counts {n : ℕ} {s t : Finset (Fin n)}
    (h : ∀ j : Fin n, (s.filter (· ≤ j)).card = (t.filter (· ≤ j)).card) :
    s = t := by
  classical
  ext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hlt : s.filter (· < j) = t.filter (· < j) := by
      ext i
      by_cases hi : i < j
      · simp [hi, ih i hi]
      · simp [hi]
    have count (u : Finset (Fin n)) :
        (u.filter (· ≤ j)).card = (u.filter (· < j)).card + if j ∈ u then 1 else 0 := by
      by_cases hj : j ∈ u
      · have hu : u.filter (· ≤ j) = insert j (u.filter (· < j)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_insert]
          grind
        simp [hu, hj]
      · have hu : u.filter (· ≤ j) = u.filter (· < j) := by
          ext i
          simp only [Finset.mem_filter]
          grind
        simp [hu, hj]
    have he := h j
    rw [count s, count t, hlt] at he
    by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp_all

/-- At fixed cardinality, domination of every prefix count strictly lowers the sum of
one-based indices unless the two sets coincide. -/
theorem weight_lt_of_prefix_dominance {n r : ℕ} {S T : Set.powersetCard (Fin n) r}
    (hdom : ∀ j : Fin n, (T.val.filter (· ≤ j)).card ≤ (S.val.filter (· ≤ j)).card)
    (hne : S ≠ T) : (∑ i ∈ S.val, (i.val + 1)) < ∑ i ∈ T.val, (i.val + 1) := by
  classical
  have hstrict : ∃ j : Fin n, (T.val.filter (· ≤ j)).card < (S.val.filter (· ≤ j)).card := by
    by_contra! he
    exact hne (Subtype.ext (eq_of_prefix_counts (fun j => (he j).antisymm (hdom j))))
  obtain ⟨j, hj⟩ := hstrict
  have hsum : (∑ i : Fin n, (T.val.filter (· ≤ i)).card) <
      ∑ i : Fin n, (S.val.filter (· ≤ i)).card :=
    Finset.sum_lt_sum (fun i _ => hdom i) ⟨j, Finset.mem_univ _, hj⟩
  have hs := prefix_weight_balance S.val
  have ht := prefix_weight_balance T.val
  have hcard : S.val.card = T.val.card := S.property.trans T.property.symm
  rw [hcard] at hs
  omega

variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable {n : ℕ} (v : Fin n → V)

/-- On each prefix the retained rows form an independent spanning family. -/
theorem greedyIndices_prefix (k : ℕ) :
    LinearIndepOn K v ((greedyIndices K v : Set (Fin n)) ∩ {i | i.val < k}) ∧
      Submodule.span K (v '' ((greedyIndices K v : Set (Fin n)) ∩ {i | i.val < k})) =
        Submodule.span K (v '' {i | i.val < k}) := by
  classical
  induction k with
  | zero => simp [linearIndepOn_empty]
  | succ k ih =>
    by_cases hk : k < n
    · let j : Fin n := ⟨k, hk⟩
      have hnext : {i : Fin n | i.val < k + 1} = insert j {i | i.val < k} := by
        ext i
        change i.val < k + 1 ↔ i = j ∨ i.val < k
        simp only [Fin.ext_iff, j]
        omega
      have hprev : Set.Iio j = {i : Fin n | i.val < k} := rfl
      rw [hnext, Set.image_insert_eq]
      by_cases hj : j ∈ (greedyIndices K v : Set (Fin n))
      · have hnew := (mem_greedyIndices K v j).mp hj
        rw [hprev] at hnew
        rw [Set.inter_insert_of_mem hj, Set.image_insert_eq]
        constructor
        · apply (linearIndepOn_insert ?_).mpr
          · exact ⟨ih.1, ih.2 ▸ hnew⟩
          · exact fun h => lt_irrefl k h.2
        · rw [Submodule.span_insert, Submodule.span_insert, ih.2]
      · have hdep : v j ∈ Submodule.span K (v '' {i : Fin n | i.val < k}) := by
          by_contra hn
          exact hj ((mem_greedyIndices K v j).mpr (hprev ▸ hn))
        rw [Set.inter_insert_of_notMem hj, Submodule.span_insert_eq_span hdep]
        exact ih
    · have hsame : {i : Fin n | i.val < k + 1} = {i | i.val < k} := by
        ext i
        have hi := i.isLt
        change i.val < k + 1 ↔ i.val < k
        omega
      rwa [hsame]

theorem greedyIndices_span_prefix (k : ℕ) :
    Submodule.span K (v '' ((greedyIndices K v : Set (Fin n)) ∩ {i | i.val < k})) =
      Submodule.span K (v '' {i | i.val < k}) :=
  (greedyIndices_prefix K v k).2

theorem greedyIndices_linearIndepOn :
    LinearIndepOn K v (greedyIndices K v : Set (Fin n)) := by
  simpa using (greedyIndices_prefix K v n).1

private theorem card_eq_finrank_image (v : Fin n → V) {S : Finset (Fin n)}
    (hind : LinearIndepOn K v (S : Set (Fin n))) :
    S.card = Module.finrank K (Submodule.span K (v '' (S : Set (Fin n)))) := by
  rw [Set.image_eq_range, finrank_span_eq_card hind]
  simp

private theorem card_prefix_le (v : Fin n → V) {S T : Finset (Fin n)}
    (hS : LinearIndepOn K v (S : Set (Fin n))) (hT : LinearIndepOn K v (T : Set (Fin n)))
    (hspan : ∀ k : ℕ, Submodule.span K (v '' ((S : Set (Fin n)) ∩ {i | i.val < k})) =
      Submodule.span K (v '' {i : Fin n | i.val < k})) (j : Fin n) :
    (T.filter (· ≤ j)).card ≤ (S.filter (· ≤ j)).card := by
  let early := {i : Fin n | i.val < j.val + 1}
  have hp (B : Finset (Fin n)) : ((B.filter (· ≤ j) : Finset (Fin n)) : Set (Fin n)) =
      (B : Set (Fin n)) ∩ early := by
    ext i
    simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_inter_iff, early, Set.mem_ofPred_eq]
    exact and_congr_right' (Nat.lt_succ_iff.symm : i.val ≤ j.val ↔ i.val < j.val + 1)
  rw [card_eq_finrank_image K v (hT.mono (Finset.filter_subset _ _)),
    card_eq_finrank_image K v (hS.mono (Finset.filter_subset _ _)), hp, hp, hspan]
  let := Module.Finite.span_of_finite K ((Set.toFinite early).image v)
  exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono Set.inter_subset_right))

/-- Among all independent rank-sized subsets, the first basis selected in index order is
uniquely of smallest total weight. Its indices span the entire family. -/
theorem exists_isolatedBasis {r : ℕ}
    (hr : r = Module.finrank K (Submodule.span K (Set.range v))) :
    ∃ S : Set.powersetCard (Fin n) r,
      LinearIndepOn K v (S : Set (Fin n)) ∧
      Submodule.span K (v '' (S : Set (Fin n))) = Submodule.span K (Set.range v) ∧
      ∀ T : Set.powersetCard (Fin n) r, LinearIndepOn K v (T : Set (Fin n)) → S ≠ T →
        (∑ i ∈ S.val, (i.val + 1)) < ∑ i ∈ T.val, (i.val + 1) := by
  have hspan : Submodule.span K (v '' (greedyIndices K v : Set (Fin n))) =
      Submodule.span K (Set.range v) := by simpa using greedyIndices_span_prefix K v n
  have hind := greedyIndices_linearIndepOn K v
  have hcard : (greedyIndices K v).card = r := by rw [card_eq_finrank_image K v hind, hspan, hr]
  let S : Set.powersetCard (Fin n) r := Set.powersetCard.ofCard hcard
  refine ⟨S, hind, hspan, ?_⟩
  intro T hT hne
  exact weight_lt_of_prefix_dominance (card_prefix_le K v hind hT (greedyIndices_span_prefix K v)) hne

end RankQuery

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.Circuits
section

namespace OAI
namespace Computability
namespace VPVNP

variable {R S σ τ A B : Type*} {n : ℕ}

/-- Projecting a formal polynomial computed with `n` gates gives an `n`-gate circuit. -/
theorem Circuit.project_polynomial [CommRing R] (c : Circuit R σ n) (φ : Projection R σ τ) :
    (c.subst φ id).polynomial = φ.hom c.polynomial := by
  rw [Circuit.polynomial, Circuit.eval_subst, Circuit.polynomial, Circuit.eval_hom]
  congr 1 <;> funext i <;> simp [Projection.hom]

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.CircuitDescent
section

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {R S T σ : Type*} {n : ℕ}

private theorem Ref.subst_inl_comp (r : Ref R σ n) (f : R → S) (g : S → T) :
    (r.subst Sum.inl f).subst Sum.inl g = r.subst Sum.inl (g ∘ f) := by cases r <;> rfl

private theorem Program.subst_inl_comp (p : Program R σ n) (f : R → S) (g : S → T) :
    (p.subst Sum.inl f).subst Sum.inl g = p.subst Sum.inl (g ∘ f) := by
  induction p with
  | nil => rfl
  | snoc p op a b ih => simp only [Program.subst, ih, Ref.subst_inl_comp]

theorem Circuit.mapConstants_comp (c : Circuit R σ n) (f : R → S) (g : S → T) :
    (c.mapConstants f).mapConstants g = c.mapConstants (g ∘ f) := by
  simp only [Circuit.mapConstants, Circuit.subst, Ref.subst_inl_comp, Program.subst_inl_comp]

private theorem Ref.subst_inl_self (r : Ref R σ n) (f : R → R)
    (hf : ∀ x ∈ r.scalarLabels, f x = x) : r.subst Sum.inl f = r := by
  cases r with
  | const x => simp [Ref.subst, hf x (by simp [Ref.scalarLabels])]
  | var | gate => rfl

private theorem Program.subst_inl_self (p : Program R σ n) (f : R → R)
    (hf : ∀ x ∈ p.scalarLabels, f x = x) : p.subst Sum.inl f = p := by
  induction p with
  | nil => rfl
  | snoc p op a b ih =>
    rw [Program.subst, ih (fun x hx ↦ hf x (by simp [Program.scalarLabels, hx])),
      a.subst_inl_self f (fun x hx ↦ hf x (by simp [Program.scalarLabels, hx])),
      b.subst_inl_self f (fun x hx ↦ hf x (by simp [Program.scalarLabels, hx]))]

theorem Circuit.mapConstants_self (c : Circuit R σ n) (f : R → R)
    (hf : ∀ x ∈ c.scalarLabels, f x = x) : c.mapConstants f = c := by
  simp only [Circuit.mapConstants, Circuit.subst,
    c.program.subst_inl_self f (fun x hx ↦ hf x (by simp [Circuit.scalarLabels, hx])),
    c.output.subst_inl_self f (fun x hx ↦ hf x (by simp [Circuit.scalarLabels, hx]))]

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.CircuitGrammarSpan
section

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {R V H : Type*} [CommRing R] {n : ℕ}

private theorem positive_component_C (a : R) {k : ℕ} (hk : k ≠ 0) :
    homogeneousComponent k (C a : MvPolynomial V R) = 0 := by
  simp [homogeneousComponent_of_mem (isHomogeneous_C V a), hk]

private theorem Ref.read_mem_or_constant {p : Program R V n} (r : Ref R V n)
    (v : H → MvPolynomial V R) (hX : ∀ a, X a ∈ Set.range v)
    (hp : ∀ j, p.run C X j ∈ Set.range v) :
    r.read C X (p.run C X) ∈ Set.range v ∨ ∃ a, r.read C X (p.run C X) = C a := by
  cases r with
  | const a => exact Or.inr ⟨a, rfl⟩
  | var x => exact Or.inl (hX x)
  | gate j => exact Or.inl (hp j)

private theorem Ref.component_mem {p : Program R V n} (r : Ref R V n)
    (M : Submodule R (MvPolynomial V R)) {d : ℕ} (hd : 1 < d)
    (hp : ∀ j, homogeneousComponent d (p.run C X j) ∈ M) :
    homogeneousComponent d (r.read C X (p.run C X)) ∈ M := by
  cases r with
  | const a => simp [Ref.read, positive_component_C a (by omega : d ≠ 0)]
  | var x =>
    rw [Ref.read, homogeneousComponent_of_mem (isHomogeneous_X R x)]
    split
    · omega
    · exact M.zero_mem
  | gate j => exact hp j

private theorem component_product_mem {d : ℕ} (p q : MvPolynomial V R)
    (M : Submodule R (MvPolynomial V R)) (v : H → MvPolynomial V R)
    (hp : homogeneousComponent d p ∈ M) (hq : homogeneousComponent d q ∈ M)
    (hpv : p ∈ Set.range v ∨ ∃ a, p = C a) (hqv : q ∈ Set.range v ∨ ∃ a, q = C a)
    (hprod : ∀ i j a b, 0 < a → 0 < b → a + b = d →
      homogeneousComponent a (v i) * homogeneousComponent b (v j) ∈ M) :
    homogeneousComponent d (p * q) ∈ M := by
  rw [homogeneousComponent_mul]
  apply M.sum_mem
  rintro ⟨a, b⟩ hab
  have hab' : a + b = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  by_cases ha : a = 0
  · subst a
    simp only [zero_add] at hab'
    subst b
    simpa only [homogeneousComponent_zero, smul_eq_C_mul] using M.smul_mem (p.coeff 0) hq
  by_cases hb : b = 0
  · subst b
    simp only [add_zero] at hab'
    subst a
    simpa only [homogeneousComponent_zero, smul_eq_C_mul, mul_comm] using M.smul_mem (q.coeff 0) hp
  rcases hpv with ⟨i, rfl⟩ | ⟨x, rfl⟩
  · rcases hqv with ⟨j, rfl⟩ | ⟨y, rfl⟩
    · exact hprod i j a b (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) hab'
    · simp [positive_component_C y hb]
  · simp [positive_component_C x ha]

private theorem Program.components_mem (p : Program R V n) (M : Submodule R (MvPolynomial V R))
    (v : H → MvPolynomial V R) {d : ℕ} (hd : 1 < d) (hX : ∀ a, X a ∈ Set.range v)
    (hprod : ∀ i j a b, 0 < a → 0 < b → a + b = d →
      homogeneousComponent a (v i) * homogeneousComponent b (v j) ∈ M)
    (hp : ∀ j, p.run C X j ∈ Set.range v) :
    ∀ j, homogeneousComponent d (p.run C X j) ∈ M := by
  induction p with
  | nil => exact fun j ↦ j.elim0
  | snoc p op a b ih =>
    have hprev : ∀ j, p.run C X j ∈ Set.range v := fun j ↦
      by simpa only [Program.run, Fin.lastCases_castSucc] using hp j.castSucc
    have ha := a.component_mem M hd (ih hprev)
    have hb := b.component_mem M hd (ih hprev)
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Program.run, Fin.lastCases_last]
      cases op with
      | add => simpa only [BinOp.apply, map_add] using M.add_mem ha hb
      | sub => simpa only [BinOp.apply, map_sub] using M.sub_mem ha hb
      | mul =>
        exact component_product_mem _ _ M v ha hb (a.read_mem_or_constant v hX hprev)
          (b.read_mem_or_constant v hX hprev) hprod
    · simpa only [Program.run, Fin.lastCases_castSucc] using ih hprev i

/-- Every graded state of degree above one is in the span of lower-degree productions,
using the specified slots for this very circuit, including its output slot. -/
theorem Circuit.slot_component_mem (c : Circuit R V n) {d : ℕ} (hd : 1 < d)
    (M : Submodule R (MvPolynomial V R))
    (hprod : ∀ i j a b, 0 < a → 0 < b → a + b = d →
      homogeneousComponent a (c.slotPolynomial i) * homogeneousComponent b (c.slotPolynomial j)
        ∈ M) :
    ∀ h, homogeneousComponent d (c.slotPolynomial h) ∈ M := by
  have hX : ∀ a, X a ∈ Set.range c.slotPolynomial := fun a ↦ ⟨some (.inl a), rfl⟩
  have hp : ∀ j, c.program.run C X j ∈ Set.range c.slotPolynomial :=
    fun j ↦ ⟨some (.inr j), rfl⟩
  have hgate := c.program.components_mem M c.slotPolynomial hd hX hprod hp
  rintro (_ | (a | j))
  · exact c.output.component_mem M hd hgate
  · exact (Ref.var a : Ref R V n).component_mem M hd hgate
  · exact hgate j

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.CircuitGrammar
section

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial ParseGrammar

variable {R V H : Type*} [CommRing R] [Fintype V] [Fintype H] {n D : ℕ}

omit [Fintype V] in
private theorem Circuit.exists_production_labels (c : Circuit R V n)
    (state : H → Circuit.GrammarSlots V n) (surj : Function.Surjective state)
    (d : Fin D) (h : H) (hd : d.val ≠ 0) :
    ∃ w : Fin d.val → H → H → R, homogeneousComponent (d.val + 1) (c.slotPolynomial (state h)) =
      ∑ b, ∑ i, ∑ j, C (w b i j) *
        homogeneousComponent ((leftDegree d b).val + 1) (c.slotPolynomial (state i)) *
        homogeneousComponent ((rightDegree d b).val + 1) (c.slotPolynomial (state j)) := by
  classical
  let prod (s : Fin d.val × H × H) : MvPolynomial V R :=
    homogeneousComponent ((leftDegree d s.1).val + 1) (c.slotPolynomial (state s.2.1)) *
    homogeneousComponent ((rightDegree d s.1).val + 1) (c.slotPolynomial (state s.2.2))
  have hmem : homogeneousComponent (d.val + 1) (c.slotPolynomial (state h)) ∈
      Submodule.span R (Set.range prod) := by
    apply c.slot_component_mem (by omega)
    intro i j a b ha hb hab
    obtain ⟨i', rfl⟩ := surj i
    obtain ⟨j', rfl⟩ := surj j
    let split : Fin d.val := ⟨a - 1, by omega⟩
    have hl : (leftDegree d split).val + 1 = a := by change a - 1 + 1 = a; omega
    have hr : (rightDegree d split).val + 1 = b := by
      have htotal := split_degrees d split
      omega
    rw [← hl, ← hr]
    exact Submodule.subset_span (Set.mem_range_self (split, i', j') : prod _ ∈ _)
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hmem
  refine ⟨fun b i j ↦ w (b, i, j), ?_⟩
  simpa only [Fintype.sum_prod_type, prod, smul_eq_C_mul, mul_assoc] using hw.symm

/-- A single assignment of the scalar labels represents the given circuit at every
state and every degree up to `D`. The state list can contain extra copies of any slot. -/
theorem Circuit.exists_parseGrammar_on (c : Circuit R V n) (D : ℕ)
    (state : H → Circuit.GrammarSlots V n) (surj : Function.Surjective state) :
    ∃ G : ParseGrammar R V H D, ∀ d h,
      G.eval d h = homogeneousComponent (d.val + 1) (c.slotPolynomial (state h)) := by
  classical
  let binary (d : Fin D) (h : H) : Fin d.val → H → H → R :=
    if hd : d.val ≠ 0 then (c.exists_production_labels state surj d h hd).choose
    else fun _ _ _ ↦ 0
  let G : ParseGrammar R V H D :=
    ⟨fun h v ↦ (c.slotPolynomial (state h)).coeff (Finsupp.single v 1), binary⟩
  refine ⟨G, G.eval_eq_of_recurrence _ ?_ ?_⟩
  · intro d h hd
    simpa only [hd, zero_add] using homogeneousComponent_one_eq_sum (c.slotPolynomial (state h))
  · intro d h hd
    simpa only [G, binary, dite_eq_left hd] using
      (c.exists_production_labels state surj d h hd).choose_spec

/-- The state count is one plus the number of variables and binary gates. -/
theorem Circuit.card_grammarSlots (V : Type*) [Fintype V] (n : ℕ) :
    Fintype.card (Circuit.GrammarSlots V n) = Fintype.card V + n + 1 := by
  simp [GrammarSlots]

/-- The prescribed rectangular table can be padded to any sufficiently large width.
The start slot is number zero (number one in the paper). -/
theorem Circuit.exists_parseGrammar_fin (c : Circuit R V n) (D S : ℕ)
    (hS : Fintype.card V + n + 1 ≤ S) :
    ∃ G : ParseGrammar R V (Fin S) D, ∀ d,
      G.eval d ⟨0, by omega⟩ = homogeneousComponent (d.val + 1) c.polynomial := by
  classical
  obtain ⟨e⟩ : Nonempty (Circuit.GrammarSlots V n ↪ Fin S) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [card_grammarSlots, Fintype.card_fin])
  let start : Fin S := ⟨0, by omega⟩
  let switch := Equiv.swap (e none) start
  let state : Fin S → Circuit.GrammarSlots V n := Function.invFun e ∘ switch
  have hs : Function.Surjective state :=
    (Function.leftInverse_invFun e.injective).surjective.comp switch.surjective
  obtain ⟨G, hG⟩ := c.exists_parseGrammar_on D state hs
  have hstart : state start = none := by
    simp only [state, switch, Function.comp_apply, Equiv.swap_apply_right]
    exact Function.leftInverse_invFun e.injective none
  exact ⟨G, fun d ↦ by simpa only [hstart, slotPolynomial] using hG d start⟩

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SmallPrime
section

namespace OAI
namespace Computability
namespace VPVNP

/-- A positive integer of at most `B + 1` binary digits has a nondividing
prime bounded quadratically in `B`. -/
theorem exists_small_prime_not_dvd {D B : ℕ} (hD : D ≠ 0) (hB : D ≤ 2 ^ B) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 * (B + 2) ^ 2 ∧ ¬ p ∣ D := by
  let n := 2 * (B + 2) ^ 2
  let k := 2 * (B + 2)
  have hn : n ≠ 0 := by dsimp [n]; positivity
  have hsize : n + 1 ≤ 2 ^ k := Nat.two_mul_sq_add_one_le_two_pow_two_mul _
  by_contra! hall
  have hlcm : Nat.lcmUpto n ∣ D ^ k := by
    apply (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero n) (pow_ne_zero _ hD)).mp
    intro p hp
    rw [Nat.factorization_lcmUpto n hp, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hpn : p ≤ n
    · have he : p.log n ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp <|
        (Nat.pow_le_pow_left hp.two_le _).trans ((Nat.pow_log_le_self p hn).trans (by omega))
      have hpos := hp.factorization_pos_of_dvd hD (hall p hp hpn)
      exact he.trans (Nat.le_mul_of_pos_right _ hpos)
    · simp [Nat.log_of_lt (by omega : n < p)]
  have hbound : 2 ^ n ≤ 2 ^ (k + B * k) := calc
    2 ^ n ≤ (n + 1) * Nat.lcmUpto n := Chebyshev.two_pow_le_mul_lcmUpto n
    _ ≤ 2 ^ k * (2 ^ B) ^ k := Nat.mul_le_mul hsize
      ((Nat.le_of_dvd (Nat.pow_pos (Nat.pos_of_ne_zero hD)) hlcm).trans (Nat.pow_le_pow_left hB _))
    _ = _ := by rw [pow_add, pow_mul (2 : ℕ) B k]
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hbound
  dsimp [n, k] at this
  nlinarith

/-- The integer minor stays nonzero modulo a prime with the same bound. -/
theorem exists_small_prime_not_dvd_int {D : ℤ} {B : ℕ} (hD : D ≠ 0) (hB : D.natAbs ≤ 2 ^ B) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 * (B + 2) ^ 2 ∧ ¬ (p : ℤ) ∣ D := by
  obtain ⟨p, hp, hbound, hn⟩ := exists_small_prime_not_dvd (Int.natAbs_ne_zero.mpr hD) hB
  exact ⟨p, hp, hbound, fun h ↦ hn (by simpa using (Int.natAbs_dvd_natAbs.mpr h))⟩

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.CertificateReduction
section

namespace OAI
namespace Computability
namespace VPVNP

namespace CertificateReduction

open Set VPVNP.Crossing VPVNP.RankQuery

variable {n m q : ℕ}

private theorem exists_nonzero_minor {K : Type*} [Field K] (M : Matrix (Fin n) (Fin m) K) :
    ∃ I J, compound M.rank M I J ≠ 0 := by
  obtain ⟨I, hI, _⟩ := exists_isolatedBasis K M.row M.rank_eq_finrank_span_row
  obtain ⟨J, hJ, _⟩ := exists_isolatedBasis K M.col M.rank_eq_finrank_span_cols
  exact ⟨I, J, (compound_ne_zero_iff M rfl I J).mpr ⟨hI, hJ⟩⟩

theorem cast_compound (R : Type*) [CommRing R] (M : Matrix (Fin n) (Fin m) ℤ)
    (I : powersetCard (Fin n) q) (J : powersetCard (Fin m) q) :
    compound q (castMatrix R M) I J = (compound q M I J : ℤ) := by
  exact ((Int.castRingHom R).map_det _).symm

/-- Reduction of an integer matrix modulo a prime cannot increase its rational rank. -/
theorem rank_mod_le_rat (M : Matrix (Fin n) (Fin m) ℤ) (p : ℕ) [Fact p.Prime] :
    (castMatrix (ZMod p) M).rank ≤ (castMatrix ℚ M).rank := by
  by_contra! hlt
  obtain ⟨I, J, hIJ⟩ := exists_nonzero_minor (castMatrix (ZMod p) M)
  have hz := compound_eq_zero_of_rank_lt (castMatrix ℚ M) hlt I J
  rw [cast_compound] at hz hIJ
  have hint : compound _ M I J = 0 := by exact_mod_cast hz
  exact hIJ (by rw [hint, Int.cast_zero])

/-- A target is outside the row span precisely when adding it raises rank. -/
theorem rank_lt_augment_iff {K : Type*} [Field K] (M : Matrix (Fin n) (Fin m) K)
    (v : Fin m → K) :
    M.rank < (augment M v).rank ↔ v ∉ Submodule.span K (range M.row) := by
  have hr : range (augment M v).row = insert v (range M.row) := by
    ext w
    constructor
    · rintro ⟨i, rfl⟩
      exact Fin.cases (.inl rfl) (fun k => .inr ⟨k, rfl⟩) i
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨i.succ, rfl⟩
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, hr]
  constructor
  · intro hlt hv
    rw [Submodule.span_insert_eq_span hv] at hlt
    exact hlt.false
  · intro hv
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (Submodule.span_mono (subset_insert _ _)) (fun he => hv ?_)
    rw [he]
    exact Submodule.subset_span (mem_insert _ _)

/-- The permutation expansion bounds an integer minor of order `q` by
`q! * L^q` when all entries have absolute value at most `L`. -/
theorem natAbs_compound_le (M : Matrix (Fin n) (Fin m) ℤ) (L : ℕ)
    (hL : ∀ i j, (M i j).natAbs ≤ L) (I : powersetCard (Fin n) q)
    (J : powersetCard (Fin m) q) :
    (compound q M I J).natAbs ≤ q.factorial * L ^ q := by
  let N := M.submatrix (powersetCard.ofFinEmbEquiv.symm I) (powersetCard.ofFinEmbEquiv.symm J)
  have hn (i j : Fin q) : AbsoluteValue.abs (N i j) ≤ (L : ℤ) := by
    rw [AbsoluteValue.abs_apply, Int.abs_eq_natAbs]
    exact_mod_cast hL _ _
  have h := Matrix.det_le hn
  simp only [AbsoluteValue.abs_apply, Int.abs_eq_natAbs, Fintype.card_fin, nsmul_eq_mul] at h
  change N.det.natAbs ≤ q.factorial * L ^ q
  exact_mod_cast h

end CertificateReduction

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveDimension
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

/-- The component through an isolated special-fiber point has a nonvanishing
parameter and local dimension one, provided the ambient local dimension is
larger than the number of equations. -/
theorem exists_horizontal_component {R : Type*} [CommRing R] [IsNoetherianRing R]
    (eqns : Finset R) (t : R) (m : Ideal R)
    (isolated : m ∈ (Ideal.span (eqns : Set R) ⊔ Ideal.span {t}).minimalPrimes)
    (dimension : (eqns.card : ℕ∞) < m.height) :
    ∃ P ∈ (Ideal.span (eqns : Set R)).minimalPrimes, P < m ∧ t ∉ P ∧
      (m.map (Ideal.Quotient.mk P)).height = 1 := by
  let I := Ideal.span (eqns : Set R)
  have : m.IsPrime := isolated.isPrime
  obtain ⟨P, hP, hPm⟩ := Ideal.exists_minimalPrimes_le (I := I)
    (le_sup_left.trans isolated.le)
  have : P.IsPrime := hP.isPrime
  have hlt : P < m := lt_of_le_of_ne hPm (fun e => by
    have bound := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hP
    exact dimension.not_ge (e ▸ bound))
  have htP : t ∉ P := fun ht => hlt.not_ge (isolated.2
    ⟨hP.isPrime, sup_le hP.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht))⟩ hPm)
  have hiso : m ∈ (P ⊔ Ideal.span {t}).minimalPrimes := by
    refine ⟨⟨isolated.isPrime, sup_le hPm (le_sup_right.trans isolated.le)⟩, ?_⟩
    intro Q hQ hQm
    exact isolated.2 ⟨hQ.1, (sup_le_sup_right hP.le _).trans hQ.2⟩ hQm
  have hne : m.map (Ideal.Quotient.mk P) ≠ ⊥ := by
    rw [ne_eq, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact hlt.not_ge
  refine ⟨P, hP, hlt, htP, le_antisymm (Ideal.map_height_le_one_of_mem_minimalPrimes hiso) ?_⟩
  exact Order.one_le_iff_ne_zero.mpr (mt Ideal.height_eq_zero_iff_eq_bot.mp hne)

/-- A nonzero parameter vanishing at a point of an integral component gives a
dominant map from the component to the affine line over the ground field. -/
theorem parameter_dominant {K A : Type*} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    (t : A) (ht : t ≠ 0) (point : Ideal A) (proper : point ≠ ⊤) (at_zero : t ∈ point) :
    Function.Injective (Polynomial.aeval (R := K) t) :=
  transcendental_iff_injective.mp fun h =>
    proper (point.eq_top_of_isUnit_mem at_zero (h.isIntegral.isUnit ht))

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveAffineDimension
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

/-- Every closed point of affine space in dimension `n` has height `n`. -/
theorem affineSpace_point_height {K : Type*} [Field K] (n : ℕ)
    (m : Ideal (MvPolynomial (Fin n) K)) [m.IsMaximal] : m.height = n := by
  induction n with
  | zero =>
    have h := Ideal.height_le_ringKrullDim_of_ne_top (Ideal.IsPrime.ne_top' (I := m))
    simpa using h
  | succ n ih =>
    let e := (MvPolynomial.finSuccEquiv K n).toRingEquiv
    let Q := m.map e
    have : Q.IsMaximal := Ideal.map_isMaximal_of_equiv e
    let p := Q.under (MvPolynomial (Fin n) K)
    have : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing Q
    have : Q.LiesOver p := ⟨rfl⟩
    have hm : Q.height = m.height := e.height_map m
    rw [← hm, Polynomial.height_eq_height_add_one p Q, ih p, Nat.cast_succ]

/-- An integral Noether normalization gives both the dimension and the
height of each closed point of the affine domain. -/
theorem dimension_of_normalization {K A : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] (m : Ideal A) [m.IsMaximal]
    (n : ℕ) (g : MvPolynomial (Fin n) K →ₐ[K] A)
    (hinj : Function.Injective g) (hint : g.toRingHom.IsIntegral) :
    (m.height : WithBot ℕ∞) = ringKrullDim A ∧ ringKrullDim A = n := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let R := MvPolynomial (Fin n) K
  let : Algebra R A := g.toRingHom.toAlgebra
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : Algebra.IsIntegral R A := ⟨hint⟩
  have : IsIntegrallyClosed R := inferInstanceAs (IsIntegrallyClosed (MvPolynomial (Fin n) K))
  let p := m.under R
  have : m.LiesOver p := ⟨rfl⟩
  have : p.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal m
  have hheight : (n : ℕ∞) ≤ m.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p m, affineSpace_point_height n p]
    exact le_self_add
  have hdim : ringKrullDim A ≤ ringKrullDim R := by
    apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R A))
    intro P Q hPQ
    exact Ideal.IsIntegral.comap_lt_comap (R := R) (I := P.asIdeal) (J := Q.asIdeal) hPQ
  have hR : ringKrullDim R = n := by simp [R]
  rw [hR] at hdim
  have low : (n : WithBot ℕ∞) ≤ m.height := by exact_mod_cast hheight
  have high : (m.height : WithBot ℕ∞) ≤ ringKrullDim A :=
    Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'
  exact ⟨le_antisymm high (hdim.trans low), le_antisymm hdim (low.trans high)⟩

/-- Closed points of an affine domain all have the full Krull dimension.
Noether normalization gives a finite polynomial subring; going down lifts
the full chain at the contracted closed point. -/
theorem affineDomain_point_height {K A : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] (m : Ideal A) [m.IsMaximal] :
    (m.height : WithBot ℕ∞) = ringKrullDim A := by
  obtain ⟨n, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K A
  exact (dimension_of_normalization m n g hinj hint).1

/-- A finite isolated special fiber and the expected local dimension give an
affine curve through the retained point, with a dominant parameter. -/
theorem exists_affine_curve {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (eqns : Finset A) (t : A) (m : Ideal A) [m.IsMaximal]
    (isolated : m ∈ (Ideal.span (eqns : Set A) ⊔ Ideal.span {t}).minimalPrimes)
    (dimension : (eqns.card : ℕ∞) < m.height) :
    ∃ P ∈ (Ideal.span (eqns : Set A)).minimalPrimes, P < m ∧ ringKrullDim (A ⧸ P) = 1 ∧
      Function.Injective (Polynomial.aeval (R := K) (Ideal.Quotient.mk P t)) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  obtain ⟨P, hP, hPm, htP, hheight⟩ := exists_horizontal_component eqns t m isolated dimension
  have : P.IsPrime := hP.isPrime
  let pt := m.map (Ideal.Quotient.mk P)
  have : pt.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le
    Ideal.Quotient.mk_surjective (by simpa using hPm.le)
  refine ⟨P, hP, hPm, ?_, parameter_dominant _ (mt Ideal.Quotient.eq_zero_iff_mem.mp htP)
    pt Ideal.IsPrime.ne_top' ?_⟩
  · rw [← affineDomain_point_height (K := K) pt]
    change (m.map (Ideal.Quotient.mk P)).height = (1 : WithBot ℕ∞)
    rw [hheight, WithBot.coe_one]
  · apply Ideal.mem_map_of_mem
    have le : Ideal.span ({t} : Set A) ≤ m := le_sup_right.trans isolated.le
    exact le (Ideal.subset_span (Set.mem_singleton t))

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchSlice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Finset

/-- Each digit string of length `k` gives an exponent below `b^k`. -/
theorem digitExponent_lt {k b : ℕ} (hb : 1 < b) {ν : Fin k → ℕ} (hν : ∀ i, ν i < b) :
    digitExponent b ν < b ^ k := by
  have hd : ∀ v ∈ List.ofFn ν, v < b := by simpa using hν
  simpa [digitExponent] using Nat.ofDigits_lt_base_pow_length hb hd

/-- Distinct bounded multiindices have distinct slice exponents, also with leading zero digits. -/
theorem digitExponent_inj {k b : ℕ} (hb : 1 < b) {ν μ : Fin k → ℕ}
    (hν : ∀ i, ν i < b) (hμ : ∀ i, μ i < b) (he : digitExponent b ν = digitExponent b μ) :
    ν = μ :=
  List.ofFn_inj.mp <| Nat.ofDigits_inj_of_len_eq hb (by simp)
    (by simpa using hν) (by simpa using hμ) he

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchFiberLocus
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {K σ A : Type*} [Field K] [IsAlgClosed K] [Finite σ] [CommRing A]

/-- A prime ideal of a polynomial ring over an algebraically closed field with finite
geometric zero set is a closed point. -/
theorem prime_isMaximal_of_finite_locus (P : Ideal (MvPolynomial σ K)) [hP : P.IsPrime]
    (hf : (zeroLocus K P).Finite) : P.IsMaximal := by
  classical
  let points := hf.toFinset
  let m (x : σ → K) := vanishingIdeal K {x}
  have hle : points.inf m ≤ P := by
    intro g hg
    rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) P]
    intro x hx
    have hx' : x ∈ points := hf.mem_toFinset.mpr hx
    exact (Finset.inf_le (f := m) hx' hg) x rfl
  obtain ⟨x, _, hx⟩ := hP.inf_le'.mp hle
  have hm : (m x).IsMaximal := inferInstanceAs (vanishingIdeal K {x}).IsMaximal
  exact (hm.eq_of_le hP.ne_top hx) ▸ hm

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchDegreeGraph
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial Algebra

variable {I K : Type*} [Field K] {h : ℕ}

private theorem lifted_substitute (Y : I → MvPolynomial (Fin h) K) (q : MvPolynomial I K) :
    aeval (fun i => rename Fin.succ (Y i)) q = rename Fin.succ (aeval Y q) := by
  rw [← comp_aeval]; rfl

/-- An equation nonzero at the target expresses the new parameter in the graph algebra. -/
theorem parameter_mem_graph (Y : I → MvPolynomial (Fin h) K) (c : I → K)
    (q : MvPolynomial I K) (hq : aeval Y q = 0) (hc : eval c q ≠ 0) :
    X (0 : Fin (h+1)) ∈ adjoin K (Set.range (realizedDifferences Y c)) := by
  let S := adjoin K (Set.range (realizedDifferences Y c))
  let y (i) := rename Fin.succ (Y i)
  have hy (i) : y i ∈ S := by
    have h := subset_adjoin (R := K) (Set.mem_range_self (f := realizedDifferences Y c) (.inl i))
    simpa [realizedDifferences, liftParametrization, differenceCoordinates, y, S] using h
  have hd (i) : X 0 * (y i - C (c i)) ∈ S := by
    have h := subset_adjoin (R := K) (Set.mem_range_self (f := realizedDifferences Y c) (.inr i))
    simpa [realizedDifferences, liftParametrization, differenceCoordinates, y, S] using h
  have ht (p : MvPolynomial I K) : X 0 * (aeval y p - C (eval c p)) ∈ S := by
    induction p using MvPolynomial.induction_on with
    | C x => simp
    | add p q hp hq =>
      simp only [map_add, add_sub_add_comm, mul_add]
      exact S.add_mem hp hq
    | mul_X p i hp =>
      simp only [map_mul, aeval_X, eval_X]
      convert! S.add_mem (S.mul_mem hp (hy i)) (S.mul_mem (S.algebraMap_mem (eval c p)) (hd i))
        using 1
      change _ = _ + C (eval c p) * _
      ring
  have h0 : aeval y q = 0 := by rw [lifted_substitute, hq, map_zero]
  have he := S.mul_mem (S.algebraMap_mem (-(eval c q)⁻¹)) (ht q)
  rw [h0, zero_sub, mul_neg] at he
  change C (-(eval c q)⁻¹) * -(X 0 * C (eval c q)) ∈ S at he
  simpa [mul_left_comm, ← map_mul, hc] using he

/-- The formal graph functions have degree at most two in the parameter and outputs. -/
theorem differenceCoordinates_degree (c : I → K) (i : I ⊕ I) :
    (differenceCoordinates c i).totalDegree ≤ 2 := by
  cases i with
  | inl i => simp [differenceCoordinates]
  | inr i =>
    apply (totalDegree_mul ..).trans
    rw [totalDegree_X]
    have hd := totalDegree_sub_C_le (X (some i) : MvPolynomial (Option I) K) (c i)
    rw [totalDegree_X] at hd
    omega

/-- The realized coordinates have degree at most `d + 1` in the parameters. -/
theorem realizedDifferences_degree {d : ℕ} (Y : I → MvPolynomial (Fin h) K)
    (hY : ∀ i, (Y i).totalDegree ≤ d) (c : I → K) (i : I ⊕ I) :
    (realizedDifferences Y c i).totalDegree ≤ d+1 := by
  cases i with
  | inl i =>
    simpa only [realizedDifferences, Function.comp_apply, differenceCoordinates, Sum.elim_inl,
      liftParametrization, aeval_X, Option.elim_some] using
      ((totalDegree_rename_le Fin.succ (Y i)).trans ((hY i).trans (Nat.le_succ d)))
  | inr i =>
    simp only [realizedDifferences, Function.comp_apply, differenceCoordinates, Sum.elim_inr,
      liftParametrization, map_mul, map_sub, aeval_X, aeval_C, algebraMap_eq, Option.elim_some,
      Option.elim_none]
    apply (totalDegree_mul ..).trans
    rw [totalDegree_X, Nat.add_comm]
    apply Nat.add_le_add_right
    apply (totalDegree_sub ..).trans
    simpa using (totalDegree_rename_le Fin.succ (Y i)).trans (hY i)

/-- Substituting polynomials of degree at most `b` multiplies total degree by at most `b`. -/
theorem substitute_degree {V W : Type*} {b : ℕ} (f : V → MvPolynomial W K)
    (hf : ∀ i, (f i).totalDegree ≤ b) (q : MvPolynomial V K) :
    (aeval f q).totalDegree ≤ b*q.totalDegree := by
  classical
  conv_lhs => rw [q.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro a ha
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add]
  calc
    _ ≤ ∑ i ∈ a.support, (f i ^ a i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ a.support, a i * b := Finset.sum_le_sum fun i _ =>
      (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (hf i))
    _ ≤ b*q.totalDegree := by
      rw [← Finset.sum_mul, Nat.mul_comm b]
      exact Nat.mul_le_mul_right _ (le_totalDegree ha)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchDegreeRational
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {K L : Type*} [Field K] [Infinite K] [Field L] [Algebra K L] {m d : ℕ}

/-- A rational parametrization in `m` variables with `m+1` output coordinates satisfies
a nonzero relation of singly exponential degree. The parameters may be evaluated in any
extension field where the common denominator is nonzero. -/
theorem rational_perron_relation (x : Fin m → L) (g : Fin (m+1) → L)
    (den : MvPolynomial (Fin m) K) (num : Fin (m+1) → MvPolynomial (Fin m) K)
    (hden : aeval x den ≠ 0) (hd : den.totalDegree ≤ d) (hn : ∀ i, (num i).totalDegree ≤ d)
    (hfrac : ∀ i, g i * aeval x den = aeval x (num i)) :
    ∃ P : MvPolynomial (Fin (m+1)) K, P ≠ 0 ∧
      P.totalDegree ≤ perronSimplexBound (m+1) (d+1) ∧ aeval g P = 0 := by
  classical
  let scale (p : MvPolynomial (Fin m) K) : MvPolynomial (Fin (m+1)) K :=
    X 0 * rename Fin.succ p
  let cone : Fin ((m+1)+1) → MvPolynomial (Fin (m+1)) K := Fin.cons (scale den) (scale ∘ num)
  have hdeg (p : MvPolynomial (Fin m) K) (hp : p.totalDegree ≤ d) : (scale p).totalDegree ≤ d+1 := by
    apply (totalDegree_mul ..).trans
    rw [totalDegree_X, Nat.add_comm]
    exact Nat.add_le_add_right ((totalDegree_rename_le Fin.succ p).trans hp) 1
  obtain ⟨W, hW, hWd, hWzero⟩ := perron_relation cone
    (fun i => Fin.cases (hdeg den hd) (fun j => hdeg (num j) (hn j)) i)
  have hpoint : ∃ y : Fin ((m+1)+1) → K, eval y (W * X 0) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hW (X_ne_zero 0) (MvPolynomial.funext fun y => by simpa using h y)
  obtain ⟨y, hy⟩ := hpoint
  rw [map_mul, eval_X, mul_ne_zero_iff] at hy
  let k := y 0
  let slice : Fin ((m+1)+1) → MvPolynomial (Fin (m+1)) K :=
    Fin.cons (C k) (fun i => C k * X i)
  let P := aeval slice W
  have hval : aeval (fun i : Fin (m+1) => y i.succ / k) P = eval y W := by
    let ev := aeval (R := K) (fun i : Fin (m+1) => y i.succ / k)
    have he : (fun i => ev (slice i)) = y := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [ev, slice, k]
      · simp [ev, slice, k, mul_comm (y 0), hy.2]
    change ev (aeval slice W) = _
    rw [← AlgHom.comp_apply, comp_aeval, he, aeval_eq_eval]
  have hP : P ≠ 0 := by
    intro h
    exact hy.1 (by rwa [h, map_zero, eq_comm] at hval)
  have hPd : P.totalDegree ≤ W.totalDegree := by
    have hs (i) : (slice i).totalDegree ≤ 1 := by
      refine Fin.cases (by simp [slice]) (fun j => ?_) i
      exact (totalDegree_mul ..).trans (by simp)
    simpa [P] using substitute_degree slice hs W
  let k' := algebraMap K L k
  let arg : Fin (m+1) → L := Fin.cons (k' / aeval x den) x
  have hscale (p : MvPolynomial (Fin m) K) :
      aeval arg (scale p) = k' / aeval x den * aeval x p := by
    simp only [scale, map_mul, aeval_X, aeval_rename]
    rfl
  have hs (i : Fin ((m+1)+1)) : aeval g (slice i) = aeval arg (cone i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [slice, cone, hscale, k', hden]
    · simp only [slice, cone, Fin.cons_succ, map_mul, aeval_C, aeval_X, Function.comp_apply,
        hscale, ← hfrac]
      field_simp [hden]
      exact mul_comm _ _
  refine ⟨P, hP, hPd.trans hWd, ?_⟩
  change aeval g (aeval slice W) = 0
  rw [← AlgHom.comp_apply, comp_aeval, funext hs, ← comp_aeval, AlgHom.comp_apply, hWzero, map_zero]

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchDegreeExtraction
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I K : Type*} [Field K] [Fintype I] {h m : ℕ}

private theorem split_rename (p : MvPolynomial (Fin h) K) :
    finSuccEquiv K h (rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C k => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, finSuccEquiv_X_succ]

omit [Fintype I] in
private theorem split_realization (Y : I → MvPolynomial (Fin h) K) (p : MvPolynomial (Option I) K) :
    (optionEquivLeft K I p).map (aeval Y).toRingHom =
      finSuccEquiv K h (liftParametrization Y p) := by
  induction p using MvPolynomial.induction_on with
  | C k => simp [liftParametrization, finSuccEquiv_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, hp]
    congr 1
    cases i <;> simp [liftParametrization, finSuccEquiv_X_zero, split_rename]

omit [Fintype I] in
private theorem target_coordinates (c : I → K) (i : I ⊕ I) :
    targetMap c (differenceCoordinates c i) = Polynomial.C (Sum.elim c (fun _ => 0) i) := by
  cases i <;> simp [targetMap, differenceCoordinates, Polynomial.coe_mapRingHom]

private theorem target_sum (c : I → K) (a : I ⊕ I → K) :
    targetMap c (∑ i, a i • differenceCoordinates c i) =
      Polynomial.C (∑ i, a i * Sum.elim c (fun _ => 0) i) := by
  simp only [smul_eq_C_mul, map_sum, map_mul, target_coordinates]
  apply Finset.sum_congr rfl
  intro i _
  simp [targetMap, Polynomial.coe_mapRingHom]

omit [Fintype I] in
private theorem target_relation (c : I → K) (Q : Fin m → MvPolynomial (Option I) K)
    (b : Fin m → K) (hb : ∀ i, targetMap c (Q i) = Polynomial.C (b i))
    (p : MvPolynomial (Fin (m+1)) K) :
    targetMap c (aeval (Fin.cons (X none) Q) p) = (finSuccEquiv K m p).map (eval b) := by
  induction p using MvPolynomial.induction_on with
  | C k => simp [targetMap, finSuccEquiv_apply, Polynomial.coe_mapRingHom]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, hp, aeval_X]
    congr 1
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [targetMap, finSuccEquiv_X_zero, Polynomial.coe_mapRingHom]
    · simpa [finSuccEquiv_X_succ] using hb k

/-- A monic relation in linear combinations of the realized graph coordinates gives a
separating equation of at most twice its total degree, taking value exactly one at the target. -/
theorem extract_separator (Y : I → MvPolynomial (Fin h) K) (c : I → K)
    (Q : Fin m → MvPolynomial (Fin (h+1)) K) (U : MvPolynomial (Fin (m+1)) K)
    (hQ : ∀ i, Q i ∈ Submodule.span K (Set.range (realizedDifferences Y c)))
    (hmon : (finSuccEquiv K m U).Monic) (hz : aeval (Fin.cons (X 0) Q) U = 0) :
    ∃ f : MvPolynomial I K, f.totalDegree ≤ 2*U.totalDegree ∧ aeval Y f = 0 ∧ eval c f = 1 := by
  classical
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun K).mp (hQ i)
  let Q' (j : Fin m) := ∑ i, a j i • differenceCoordinates c i
  let S : Fin (m+1) → MvPolynomial (Option I) K := Fin.cons (X none) Q'
  let P := aeval S U
  let k := (finSuccEquiv K m U).natDegree
  have hQ' (j) : liftParametrization Y (Q' j) = Q j := by
    simpa only [Q', map_sum, map_smul, realizedDifferences, Function.comp_apply] using ha j
  have hS : (fun i => liftParametrization Y (S i)) = Fin.cons (X 0) Q := by
    funext i
    refine Fin.cases ?_ (fun j => hQ' j) i
    simp [S, liftParametrization]
  have hP : liftParametrization Y P = 0 := by
    change liftParametrization Y (aeval S U) = 0
    rw [← AlgHom.comp_apply, comp_aeval, hS, hz]
  let b (j : Fin m) := ∑ i, a j i * Sum.elim c (fun _ => 0) i
  have hb (j) : targetMap c (Q' j) = Polynomial.C (b j) := target_sum c (a j)
  have hPdeg : P.totalDegree ≤ 2*U.totalDegree := by
    apply substitute_degree
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [S]
    · exact totalDegree_finsetSum_le fun u _ =>
        (totalDegree_smul_le ..).trans (differenceCoordinates_degree c u)
  refine ⟨(optionEquivLeft K I P).coeff k, (totalDegree_coeff_optionEquivLeft_le K I P k).trans hPdeg,
    ?_, ?_⟩
  · have h := congrArg (fun p => Polynomial.coeff p k) (split_realization Y P)
    rw [hP, map_zero, Polynomial.coeff_zero, Polynomial.coeff_map] at h
    exact h
  · have h := congrArg (fun p => Polynomial.coeff p k) (target_relation c Q' b hb U)
    change ((optionEquivLeft K I P).map (eval c)).coeff k =
      ((finSuccEquiv K m U).map (eval b)).coeff k at h
    simpa [Polynomial.coeff_map, k, hmon.coeff_natDegree] using h

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchSpecializationNumberField
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Specialization

open NumberField MvPolynomial
open scoped NumberField

universe u

/-- A prime of the ring of integers over `p` supplies a finite residue
field of cardinality at most `p^[K:ℚ]`. -/
theorem exists_residue_field (K : Type u) [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) :
    ∃ (E : Type u) (_ : Field E) (_ : CharP E p) (_ : Finite E),
      Nat.card E ≤ p ^ Module.finrank ℚ K ∧ Nonempty (𝓞 K →+* E) := by
  have hz := Nat.prime_iff_prime_int.mp hp
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime hz.ne_zero).mpr hz).isMaximal (by simpa using hz.ne_zero)
  obtain ⟨P, hmax, hP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 K)
    (Ideal.span {(p : ℤ)}) (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))]
      exact bot_le)
  let E := 𝓞 K ⧸ P
  let : Field E := Ideal.Quotient.field P
  have hmem : (p : 𝓞 K) ∈ P := by
    have h : (p : ℤ) ∈ P.under ℤ := by
      rw [Ideal.under, hP]
      exact Ideal.mem_span_singleton_self (p : ℤ)
    simpa only [Ideal.under, Ideal.mem_comap, map_natCast] using h
  have hzero : (p : E) = 0 := by
    simpa only [map_natCast] using (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  refine ⟨E, inferInstance, (CharP.charP_iff_prime_eq_zero hp).mpr hzero, inferInstance, ?_,
    ⟨Ideal.Quotient.mk P⟩⟩
  have hdiv := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hdiv
  simpa [Ideal.absNorm_apply, Submodule.cardQuot_apply, E] using
    Nat.le_of_dvd (pow_pos hp.pos _) hdiv

/-- Integral polynomial evaluations commute with reduction of their arguments. -/
private theorem map_eval_int {ι R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : ι → R) (q : MvPolynomial ι ℤ) :
    f (eval₂Hom (Int.castRingHom R) x q) = eval₂Hom (Int.castRingHom S) (f ∘ x) q := by
  rw [map_eval₂Hom]
  congr 2
  exact Subsingleton.elim _ _

private theorem localize_constants {K : Type u} [Field K] [NumberField K] (s : Finset K) :
    ∃ (d : ℤ) (_ : d ≠ 0)
      (emb : Localization.Away (d : 𝓞 K) →+* K), Function.Injective emb ∧
        ∀ x ∈ s, x ∈ Set.range emb := by
  obtain ⟨d, hd, hds⟩ := exists_integral_multiples ℤ ℚ s
  let L := Localization.Away (d : 𝓞 K)
  let j := algebraMap (𝓞 K) K
  have hunit : IsUnit (j (d : 𝓞 K)) := by
    rw [map_intCast]
    exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hd)
  let emb : L →+* K := IsLocalization.Away.lift _ hunit
  have hbase (z : 𝓞 K) : emb (algebraMap (𝓞 K) L z) = j z := IsLocalization.Away.lift_eq _ _ _
  have hinj : Function.Injective emb := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (d : 𝓞 K)) emb).mpr
    intro x y
    constructor
    · exact congrArg emb
    · intro h
      rw [hbase, hbase] at h
      exact congrArg (algebraMap (𝓞 K) L) (Subtype.val_injective h)
  refine ⟨d, hd, emb, hinj, ?_⟩
  intro x hx
  let z : 𝓞 K := ⟨d • x, hds x hx⟩
  let inv : L := IsLocalization.Away.invSelf (d : 𝓞 K)
  have he : (d : K) * emb inv = 1 := by
    have h := congrArg emb (IsLocalization.Away.mul_invSelf (S := L) (d : 𝓞 K))
    simpa only [map_mul, hbase, map_intCast, map_one] using h
  refine ⟨algebraMap (𝓞 K) L z * inv, ?_⟩
  rw [map_mul, hbase]
  change (d • x) * emb inv = x
  rw [zsmul_eq_mul, mul_comm (d : K) x, mul_assoc, he, mul_one]

/-- Lemma 9.1 for fixed number-field constants. Outside the divisors of one
nonzero integer there is a common reduction of the tuple preserving all its
integral polynomial relations and the prescribed finite list of nonvanishings. -/
theorem exists_good_reduction {ι : Type*} [Fintype ι]
    (K : Type u) [Field K] [NumberField K] (x : ι → K)
    (tests : Finset (MvPolynomial ι ℤ))
    (htests : ∀ q ∈ tests, eval₂Hom (Int.castRingHom K) x q ≠ 0) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ p : ℕ, p.Prime → (¬ (p : ℤ) ∣ d) →
      ∃ (E : Type u) (_ : Field E) (_ : CharP E p) (_ : Finite E) (x' : ι → E),
        Nat.card E ≤ p ^ Module.finrank ℚ K ∧
        (∀ q : MvPolynomial ι ℤ, eval₂Hom (Int.castRingHom K) x q = 0 →
          eval₂Hom (Int.castRingHom E) x' q = 0) ∧
        ∀ q ∈ tests, eval₂Hom (Int.castRingHom E) x' q ≠ 0 := by
  classical
  let invTest := fun q => (eval₂Hom (Int.castRingHom K) x q)⁻¹
  let s := Finset.univ.image x ∪ tests.image invTest
  obtain ⟨d, hd, emb, hinj, hrange⟩ := localize_constants s
  let L := Localization.Away (d : 𝓞 K)
  choose y hy using fun i => hrange (x i) (Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ i)))
  have htuple : emb ∘ y = x := funext hy
  have hval (q : MvPolynomial ι ℤ) :
      emb (eval₂Hom (Int.castRingHom L) y q) = eval₂Hom (Int.castRingHom K) x q := by
    rw [map_eval_int, htuple]
  refine ⟨d, hd, ?_⟩
  intro p hp hpd
  obtain ⟨E, fE, cE, finE, hcard, ⟨g⟩⟩ := exists_residue_field K p hp
  have hg : IsUnit (g (d : 𝓞 K)) := by
    rw [map_intCast, isUnit_iff_ne_zero]
    exact fun h => hpd ((CharP.intCast_eq_zero_iff E p d).mp h)
  let red : L →+* E := IsLocalization.Away.lift _ hg
  refine ⟨E, fE, cE, finE, red ∘ y, hcard, ?_, ?_⟩
  · intro q hq
    have hz : eval₂Hom (Int.castRingHom L) y q = 0 := hinj ((hval q).trans (hq.trans (map_zero emb).symm))
    rw [← map_eval_int, hz, map_zero]
  · intro q hq
    obtain ⟨w, hw⟩ := hrange (invTest q) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
    have hunit : eval₂Hom (Int.castRingHom L) y q * w = 1 := by
      apply hinj
      rw [map_mul, map_one, hval, hw]
      exact mul_inv_cancel₀ (htests q hq)
    have h := congrArg red hunit
    rw [map_mul, map_one, map_eval_int] at h
    exact left_ne_zero_of_mul (h ▸ one_ne_zero)

end Specialization

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchSpecializationConstants
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Specialization

open MvPolynomial

universe u v

/-- Over any base field, a tuple with a finite list of required inequations
specializes into a finite extension, preserving all its integral equations. -/
theorem exists_finiteExtension_realization {ι : Type u} [Fintype ι]
    (F : Type v) [Field F] (K : Type*) [Field K] [Algebra F K] (x : ι → K)
    (tests : Finset (MvPolynomial ι ℤ))
    (htests : ∀ q ∈ tests, eval₂Hom (Int.castRingHom K) x q ≠ 0) :
    ∃ (L : Type (max u v)) (_ : Field L) (_ : Algebra F L) (_ : Module.Finite F L) (y : ι → L),
      (∀ q : MvPolynomial ι ℤ, eval₂Hom (Int.castRingHom K) x q = 0 →
        eval₂Hom (Int.castRingHom L) y q = 0) ∧
      ∀ q ∈ tests, eval₂Hom (Int.castRingHom L) y q ≠ 0 := by
  classical
  let T := ι ⊕ ↥tests
  let A := MvPolynomial T F
  let vars : ι → A := X ∘ Sum.inl
  let lift := eval₂Hom (Int.castRingHom A) vars
  let f : A →+* K := eval₂Hom (algebraMap F K) (Sum.elim x (fun q => (eval₂Hom (Int.castRingHom K) x q.val)⁻¹))
  have hf (q : MvPolynomial ι ℤ) : f (lift q) = eval₂Hom (Int.castRingHom K) x q := by
    rw [show lift q = eval₂Hom _ vars q from rfl, map_eval₂Hom]
    congr 2
    · exact Subsingleton.elim _ _
    · funext i
      exact eval₂Hom_X' _ _ _
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal (RingHom.ker f) (RingHom.ker_ne_top _)
  let L := A ⧸ P
  let : Field L := Ideal.Quotient.field P
  have : Algebra.IsIntegral F L := by
    rw [← algebraMap_isIntegral_iff]
    exact comp_C_integral_of_surjective_of_isJacobsonRing (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  have : Module.Finite F L := Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨inferInstance, inferInstance⟩
  let g : A →+* L := Ideal.Quotient.mk P
  let y := g ∘ vars
  have hg (q : MvPolynomial ι ℤ) : g (lift q) = eval₂Hom (Int.castRingHom L) y q := by
    rw [show lift q = eval₂Hom _ vars q from rfl, map_eval₂Hom]
    congr 2
  have desc (a : A) (ha : f a = 0) : g a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha)
  refine ⟨L, inferInstance, inferInstance, inferInstance, y, fun q hq => (hg q).symm.trans (desc _ ((hf q).trans hq)), ?_⟩
  intro q hq
  let v : A := X (Sum.inr (⟨q, hq⟩ : ↥tests))
  have h : f (lift q * v - 1) = 0 := by
    rw [map_sub, map_mul, map_one, hf]
    change _ * (eval₂Hom (algebraMap F K) _ (X (Sum.inr (⟨q, hq⟩ : ↥tests)))) - 1 = 0
    rw [eval₂Hom_X']
    exact sub_eq_zero.mpr (mul_inv_cancel₀ (htests q hq))
  have h' := desc _ h
  rw [map_sub, map_mul, map_one, hg, sub_eq_zero] at h'
  exact left_ne_zero_of_mul (h' ▸ one_ne_zero)

/-- Specialization to a number field keeps every integral identity and the
prescribed nonvanishings of an arbitrary characteristic-zero tuple. -/
theorem exists_numberField_realization {ι : Type u} [Fintype ι]
    (K : Type*) [Field K] [CharZero K] (x : ι → K)
    (tests : Finset (MvPolynomial ι ℤ))
    (htests : ∀ q ∈ tests, eval₂Hom (Int.castRingHom K) x q ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (y : ι → L),
      (∀ q : MvPolynomial ι ℤ, eval₂Hom (Int.castRingHom K) x q = 0 →
        eval₂Hom (Int.castRingHom L) y q = 0) ∧
      ∀ q ∈ tests, eval₂Hom (Int.castRingHom L) y q ≠ 0 := by
  obtain ⟨L, fL, _, _, y, hy, ht⟩ := exists_finiteExtension_realization ℚ K x tests htests
  exact ⟨L, fL, NumberField.of_module_finite ℚ L, y, hy, ht⟩

/-- In fixed positive characteristic, the tuple of tensor constants can be
realized over one finite field of that characteristic. -/
theorem exists_finiteField_realization {ι : Type u} [Fintype ι]
    (K : Type*) [Field K] (p : ℕ) [CharP K p] (hp : p.Prime) (x : ι → K)
    (tests : Finset (MvPolynomial ι ℤ))
    (htests : ∀ q ∈ tests, eval₂Hom (Int.castRingHom K) x q ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (_ : CharP L p) (_ : Finite L) (y : ι → L),
      (∀ q : MvPolynomial ι ℤ, eval₂Hom (Int.castRingHom K) x q = 0 →
        eval₂Hom (Int.castRingHom L) y q = 0) ∧
      ∀ q ∈ tests, eval₂Hom (Int.castRingHom L) y q ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Algebra (ZMod p) K := ZMod.algebra _ _
  obtain ⟨L, fL, aL, _, y, hy, ht⟩ := exists_finiteExtension_realization (ZMod p) K x tests htests
  have hc : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  exact ⟨L, fL, hc, Module.finite_of_finite (ZMod p), y, hy, ht⟩

/-- For constants from any characteristic-zero field, both the exclusion
integer and the extension degree bound can be chosen before the prime. -/
theorem exists_fixed_constants_reduction {ι : Type u} [Fintype ι]
    (K : Type*) [Field K] [CharZero K] (x : ι → K)
    (tests : Finset (MvPolynomial ι ℤ))
    (htests : ∀ q ∈ tests, eval₂Hom (Int.castRingHom K) x q ≠ 0) :
    ∃ (d : ℤ) (k : ℕ), d ≠ 0 ∧ ∀ p : ℕ, p.Prime → (¬ (p : ℤ) ∣ d) →
      ∃ (E : Type u) (_ : Field E) (_ : CharP E p) (_ : Finite E) (x' : ι → E),
        Nat.card E ≤ p ^ k ∧
        (∀ q : MvPolynomial ι ℤ, eval₂Hom (Int.castRingHom K) x q = 0 →
          eval₂Hom (Int.castRingHom E) x' q = 0) ∧
        ∀ q ∈ tests, eval₂Hom (Int.castRingHom E) x' q ≠ 0 := by
  obtain ⟨L, _, _, y, hy, hytests⟩ := exists_numberField_realization K x tests htests
  obtain ⟨d, hd, hred⟩ := exists_good_reduction L y tests hytests
  refine ⟨d, Module.finrank ℚ L, hd, ?_⟩
  intro p hp hpd
  obtain ⟨E, fE, cE, finE, x', hsize, heq, ht⟩ := hred p hp hpd
  exact ⟨E, fE, cE, finE, x', hsize, fun q hq => heq q (hy q hq), ht⟩

end Specialization

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchJacobian
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial
open scoped Matrix

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- In the generic deformation the polynomial determinant itself is nonzero.
No separability hypothesis on the original slices is required. -/
theorem determinant_generic_ne_zero (A : Matrix ι ι K) :
    (Matrix.scalar ι (Polynomial.X : Polynomial K) +
      (Polynomial.C : K →+* Polynomial K).mapMatrix A).det ≠ 0 := by
  convert (-A).charpoly_monic.ne_zero using 1
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.map_neg Polynomial.C (map_neg Polynomial.C) A]

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchJacobianDegree
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial
open scoped Matrix

variable {K L ι σ : Type*} [Field K] [Field L] [Algebra K L]

/-- Partial differentiation does not increase total degree in any characteristic. -/
theorem pderiv_degree (i : σ) (p : MvPolynomial σ K) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro a ha
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le ..).trans ((Finsupp.degree_mono ?_).trans (le_totalDegree ha))
  exact tsub_le_self

variable [Fintype ι] [DecidableEq ι]

/-- Polynomial total degree of the cleared exceptional determinant in the chart variables. -/
theorem jacobianNumerator_det_degree (t : K) (den : MvPolynomial ι K) (num : ι → MvPolynomial ι K)
    {d : ℕ} (hd : den.totalDegree ≤ d) (hn : ∀ i, (num i).totalDegree ≤ d) :
    (jacobianNumerator t den num).det.totalDegree ≤ Fintype.card ι * (2*d) := by
  have hdd (j) : (pderiv j den).totalDegree ≤ d := (pderiv_degree j _).trans hd
  have hnd (i j) : (pderiv j (num i)).totalDegree ≤ d := (pderiv_degree j _).trans (hn i)
  have hentry (i j : ι) : (jacobianNumerator t den num i j).totalDegree ≤ 2*d := by
    apply (totalDegree_add ..).trans
    apply max_le
    · by_cases h : i = j
      · subst j
        simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq]
        apply (totalDegree_mul ..).trans
        rw [totalDegree_C, zero_add]
        exact (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ hd)
      · simp [Matrix.scalar, h]
    · apply (totalDegree_sub ..).trans
      rw [two_mul]
      exact max_le ((totalDegree_mul ..).trans (Nat.add_le_add hd (hnd i j)))
        ((totalDegree_mul ..).trans (Nat.add_le_add (hn i) (hdd j)))
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro π _
  apply (totalDegree_smul_le ..).trans
  refine (totalDegree_finsetProd ..).trans ?_
  exact (Finset.sum_le_sum (fun i _ => hentry (π i) i)).trans_eq (by simp)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchJacobianGeneric
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial
open scoped Matrix

variable {K T ι : Type*} [Field K] [Field T] [Algebra K T]
variable [Fintype ι] [DecidableEq ι]

omit [Algebra K T] in
/-- The monic determinant pencil remains nonzero after an injective evaluation of the parameter ring. -/
theorem determinant_generic_scalar (inc : K →+* T) (lift : Polynomial K →+* T)
    (hi : Function.Injective lift) (hc : ∀ k, lift (Polynomial.C k) = inc k) (A : Matrix ι ι K) :
    (Matrix.scalar ι (lift Polynomial.X) + inc.mapMatrix A).det ≠ 0 := by
  have he : lift.mapMatrix (Matrix.scalar ι Polynomial.X +
      (Polynomial.C : K →+* Polynomial K).mapMatrix A) =
      Matrix.scalar ι (lift Polynomial.X) + inc.mapMatrix A := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.scalar, hc]
    · simp [Matrix.scalar, hij, hc]
  rw [← he, ← RingHom.map_det]
  exact (map_ne_zero_iff lift hi).mpr (determinant_generic_ne_zero A)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.NullstellensatzGraph
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

variable {E I : Type*} [Field E] {n : ℕ}

/-- Qualitative Nullstellensatz gives a certificate before any degree bound is imposed. -/
theorem exists_certificate_of_inconsistent [IsAlgClosed E] [Fintype I]
    (F : I → MvPolynomial (Fin n) E) (hno : ¬ ∃ x : Fin n → E, ∀ i, eval x (F i) = 0) :
    ∃ A : I → MvPolynomial (Fin n) E, ∑ i, A i * F i = 1 := by
  let J := Ideal.span (Set.range F)
  have hzero : zeroLocus E J = ∅ := by
    rw [zeroLocus_span]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    apply hno
    exact ⟨x, fun i => by simpa only [aeval_eq_eval] using hx (F i) ⟨i, rfl⟩⟩
  have hrad : (1 : MvPolynomial (Fin n) E) ∈ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := E), hzero]
    intro x hx
    exact False.elim hx
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hrad
  exact Ideal.mem_span_range_iff_exists_fun.mp (by simpa using hm : 1 ∈ J)

/-- The graph functions generate the full polynomial algebra if the system is inconsistent. -/
theorem graphGenerator_adjoin [IsAlgClosed E] [Fintype I] (F : I → MvPolynomial (Fin n) E)
    (hno : ¬ ∃ x : Fin n → E, ∀ i, eval x (F i) = 0) :
    Algebra.adjoin E (Set.range (graphGenerator F)) = ⊤ := by
  let S := Algebra.adjoin E (Set.range (graphGenerator F))
  have gen (i : Fin n ⊕ I) : graphGenerator F i ∈ S :=
    Algebra.subset_adjoin ⟨i, rfl⟩
  have hrename (p : MvPolynomial (Fin n) E) : rename Fin.succ p ∈ S := by
    induction p using MvPolynomial.induction_on with
    | C c => simpa using S.algebraMap_mem c
    | add p q hp hq => simpa using S.add_mem hp hq
    | mul_X p j hp => simpa [graphGenerator] using S.mul_mem hp (gen (.inl j))
  obtain ⟨u, hu⟩ := exists_certificate_of_inconsistent F hno
  have ht : X (0 : Fin (n+1)) ∈ S := by
    have h := congrArg (fun p => X (0 : Fin (n+1)) * rename Fin.succ p) hu
    simp only [map_sum, map_mul, map_one, mul_one, Finset.mul_sum] at h
    rw [← h]
    apply S.sum_mem
    intro i _
    simpa only [graphGenerator, mul_left_comm] using S.mul_mem (hrename (u i)) (gen (.inr i))
  apply top_unique
  rw [← adjoin_range_X (σ := Fin (n+1)) (R := E)]
  apply Algebra.adjoin_le
  rintro _ ⟨j, rfl⟩
  exact Fin.cases ht (fun i => gen (.inl i)) j

/-- Every linear combination of the graph functions has the displayed affine-in-`t` form. -/
theorem graphGenerator_span_decompose [Fintype I] (F : I → MvPolynomial (Fin n) E)
    {q : MvPolynomial (Fin (n+1)) E} (hq : q ∈ Submodule.span E (Set.range (graphGenerator F))) :
    ∃ (l : Fin n → E) (c : I → E), q = (∑ j, C (l j) * X j.succ) +
      X 0 * ∑ i, C (c i) * rename Fin.succ (F i) := by
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hq
  refine ⟨fun j => v (.inl j), fun i => v (.inr i), ?_⟩
  rw [← hv, Fintype.sum_sum_type, Finset.mul_sum]
  simp only [graphGenerator, smul_eq_C_mul, mul_left_comm]

/-- Normalization by linear combinations increases the equation degree by at most one. -/
theorem graphGenerator_span_degree [Fintype I] (F : I → MvPolynomial (Fin n) E) {D : ℕ}
    (hF : ∀ i, (F i).totalDegree ≤ D) {q : MvPolynomial (Fin (n+1)) E}
    (hq : q ∈ Submodule.span E (Set.range (graphGenerator F))) : q.totalDegree ≤ D + 1 := by
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hq
  rw [← hv]
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_smul_le ..).trans
  cases i with
  | inl j => simp [graphGenerator]
  | inr i =>
    apply (totalDegree_mul ..).trans
    have h := (totalDegree_rename_le Fin.succ (F i)).trans (hF i)
    rw [totalDegree_X]
    omega

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.GraphCertificateExtraction
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

variable {E I V W : Type*} [Field E] [Fintype I]

private theorem bounded_substitution_difference
    (F : I → MvPolynomial W E) (a b : V → MvPolynomial W E) (D : ℕ)
    (ha : ∀ v, (a v).totalDegree ≤ D) (hb : ∀ v, (b v).totalDegree ≤ D)
    (c : V → I → MvPolynomial W E) (hc : ∀ v i, (c v i).totalDegree ≤ D)
    (hdiff : ∀ v, ∑ i, c v i * F i = a v - b v) (p : MvPolynomial V E) :
    ∃ A : I → MvPolynomial W E, (∀ i, (A i).totalDegree ≤ D * p.totalDegree) ∧
      ∑ i, A i * F i = aeval a p - aeval b p := by
  classical
  let property (q : MvPolynomial V E) :=
    (aeval a q).totalDegree ≤ D * q.totalDegree ∧
    ∃ A : I → MvPolynomial W E, (∀ i, (A i).totalDegree ≤ D * q.totalDegree) ∧
      ∑ i, A i * F i = aeval a q - aeval b q
  have mono : ∀ s r, property (monomial s r) := by
    apply induction_on_monomial
    · intro r
      exact ⟨by simp, fun _ => 0, by simp, by simp⟩
    · intro q v hq
      by_cases hz : q = 0
      · subst q
        exact ⟨by simp, fun _ => 0, by simp, by simp⟩
      obtain ⟨hdeg, A, hA, hAsum⟩ := hq
      have htotal : (q * X v).totalDegree = q.totalDegree + 1 := by
        rw [totalDegree_mul_of_isDomain hz (X_ne_zero v), totalDegree_X]
      simp only [property, map_mul, aeval_X, htotal, Nat.mul_add, Nat.mul_one]
      refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hdeg (ha v)), ?_⟩
      refine ⟨fun i => aeval a q * c v i + A i * b v, fun i => ?_, ?_⟩
      · exact (totalDegree_add ..).trans (max_le
          ((totalDegree_mul ..).trans (Nat.add_le_add hdeg (hc v i)))
          ((totalDegree_mul ..).trans (Nat.add_le_add (hA i) (hb v))))
      · simp only [add_mul, Finset.sum_add_distrib]
        calc
          _ = aeval a q * (∑ i, c v i * F i) + (∑ i, A i * F i) * b v := by
            rw [Finset.mul_sum, Finset.sum_mul]
            congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
          _ = _ := by rw [hdiff, hAsum]; ring
  choose A hA heq using fun s => (mono s (p.coeff s)).2
  refine ⟨fun i => ∑ s ∈ p.support, A s i, fun i => totalDegree_finsetSum_le fun s hs => ?_, ?_⟩
  · apply (hA s i).trans
    exact Nat.mul_le_mul_left _ ((totalDegree_monomial_le s _).trans (le_totalDegree hs))
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [heq, Finset.sum_sub_distrib, ← map_sum, ← p.as_sum]

private theorem separate_parameter {n : ℕ} (p : MvPolynomial (Fin n) E) :
    finSuccEquiv E n (rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C x => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp, finSuccEquiv_X_succ]

/-- Replacing the normalized coordinates by polynomials independent of the
parameter amounts to mapping the coefficients of the univariate relation. -/
private theorem specialize_parameter {n m : ℕ} (L : Fin m → MvPolynomial (Fin n) E)
    (U : MvPolynomial (Fin (m+1)) E) :
    finSuccEquiv E n (aeval (Fin.cons (X 0) (fun j => rename Fin.succ (L j))) U) =
      Polynomial.map (aeval L).toRingHom (finSuccEquiv E m U) := by
  induction U using MvPolynomial.induction_on with
  | C r => simp [finSuccEquiv_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Polynomial.map_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ, separate_parameter]

/-- Extract the bounded certificate for an inconsistent system from a monic
relation on a linear Noether normalization of its graph. -/
theorem graph_monic_certificate {n m H D : ℕ} (F : I → MvPolynomial (Fin n) E)
    (hF : ∀ i, (F i).totalDegree ≤ D)
    (Q : Fin m → MvPolynomial (Fin (n+1)) E)
    (hQ : ∀ j, Q j ∈ Submodule.span E (Set.range (graphGenerator F)))
    (U : MvPolynomial (Fin (m+1)) E) (hU : U.totalDegree ≤ H)
    (hmonic : (finSuccEquiv E m U).Monic)
    (hzero : aeval (Fin.cons (X 0) Q) U = 0) :
    ∃ A : I → MvPolynomial (Fin n) E, (∀ i, (A i).totalDegree ≤ (D+1)*H) ∧
      ∑ i, A i * F i = 1 := by
  classical
  choose l c hl using fun j => graphGenerator_span_decompose F (hQ j)
  let L (j : Fin m) : MvPolynomial (Fin n) E := ∑ i, C (l j i) * X i
  have hlift (j) : rename Fin.succ (L j) = ∑ i, C (l j i) * X i.succ := by simp [L]
  let a : Fin (m+1) → MvPolynomial (Fin (n+1)) E := Fin.cons (X 0) (fun j => rename Fin.succ (L j))
  let b : Fin (m+1) → MvPolynomial (Fin (n+1)) E := Fin.cons (X 0) Q
  let diff : Fin (m+1) → I → MvPolynomial (Fin (n+1)) E :=
    Fin.cons (fun _ => 0) (fun j i => -(X 0 * C (c j i)))
  have ha (i) : (a i).totalDegree ≤ D+1 := by
    refine Fin.cases (by simp [a]) (fun j => ?_) i
    simp only [a, Fin.cons_succ, hlift]
    apply totalDegree_finsetSum_le
    intro u _
    simpa using (totalDegree_mul (C (l j u) : MvPolynomial (Fin (n+1)) E) (X u.succ)).trans
      (by simp)
  have hb (i) : (b i).totalDegree ≤ D+1 := by
    exact Fin.cases (by simp [b]) (fun j => graphGenerator_span_degree F hF (hQ j)) i
  have hdiff (i) : ∑ v, diff i v * rename Fin.succ (F v) = a i - b i := by
    refine Fin.cases (by simp [a,b,diff]) (fun j => ?_) i
    simp only [diff, a, b, Fin.cons_succ, hl, hlift, neg_mul, Finset.sum_neg_distrib]
    rw [Finset.mul_sum]
    simp only [mul_assoc]
    abel
  have hd (i j) : (diff i j).totalDegree ≤ D+1 := by
    refine Fin.cases (by simp [diff]) (fun u => ?_) i
    simp only [diff, Fin.cons_succ, totalDegree_neg]
    exact (totalDegree_mul ..).trans (by simp)
  obtain ⟨M, hM, he⟩ := bounded_substitution_difference (fun i => rename Fin.succ (F i))
    a b (D+1) ha hb diff hd hdiff U
  have hz : aeval b U = 0 := hzero
  rw [hz, sub_zero] at he
  let d := (finSuccEquiv E m U).natDegree
  refine ⟨fun i => (finSuccEquiv E n (M i)).coeff d, fun i => ?_, ?_⟩
  · by_cases hc : (finSuccEquiv E n (M i)).coeff d = 0
    · simp [hc]
    · have := totalDegree_coeff_finSuccEquiv_add_le (M i) d hc
      change ((finSuccEquiv E n (M i)).coeff d).totalDegree ≤ _
      exact ((Nat.le_add_right _ d).trans this).trans ((hM i).trans (Nat.mul_le_mul_left _ hU))
  · have ht := congrArg (fun p => (finSuccEquiv E n p).coeff d) he
    change _ = (finSuccEquiv E n (aeval (Fin.cons (X 0) (fun j => rename Fin.succ (L j))) U)).coeff d at ht
    rw [specialize_parameter, Polynomial.coeff_map, hmonic.coeff_natDegree, map_one] at ht
    simpa only [map_sum, map_mul, separate_parameter, Polynomial.finsetSum_coeff,
      Polynomial.coeff_mul_C] using ht

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SliceGeometryPinning
section

namespace OAI
namespace Computability
namespace VPVNP

namespace SliceGeometry

open Set

variable {K E : Type*} [Field K] [Field E] [Algebra K E] {t : ℕ}

private theorem exists_base_point [Fintype K] {S : Set E} {B : ℕ}
    (h : Sᶜ.Finite) (hc : Sᶜ.ncard ≤ B) (hB : B < Fintype.card K) :
    ∃ c : K, algebraMap K E c ∈ S := by
  by_contra! hall
  let f (c : K) : ↥(Sᶜ) := ⟨algebraMap K E c, hall c⟩
  let : Finite ↥(Sᶜ) := finite_coe_iff.mpr h
  have hle := Nat.card_le_card_of_injective f (fun _ _ he => (algebraMap K E).injective
    (congrArg Subtype.val he))
  change Nat.card K ≤ Sᶜ.ncard at hle
  exact hB.not_ge ((Nat.card_eq_fintype_card (α := K)) ▸ hle.trans hc)

private theorem insert_pin (V : Set (Fin t → E)) (s : Finset (Fin t)) (a : Fin t → K)
    (i : Fin t) (hi : i ∉ s) (c : K) :
    pinnedPoints V (insert i s) (Function.update a i c) =
      pinnedPoints V s a ∩ {x | x i = algebraMap K E c} := by
  ext x
  constructor
  · rintro ⟨hv, hx⟩
    refine ⟨⟨hv, fun j hj => ?_⟩, ?_⟩
    · have hji : j ≠ i := fun e => hi (e ▸ hj)
      simpa only [Function.update_of_ne hji] using hx j (Finset.mem_insert_of_mem hj)
    · change x i = algebraMap K E c
      simpa only [Function.update_self] using hx i (Finset.mem_insert_self ..)
  · rintro ⟨⟨hv, hx⟩, hc⟩
    refine ⟨hv, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hs
    · change x j = algebraMap K E c at hc
      simpa only [Function.update_self] using hc
    · have hji : j ≠ i := fun e => hi (e ▸ hs)
      rw [Function.update_of_ne hji]
      exact hx j hs

omit [Field E] in
private theorem bounded_set_of_coordinate_images {W : Set (Fin t → E)} {B : ℕ}
    (h : ∀ i, (coordinateImage W i).Finite ∧ (coordinateImage W i).ncard ≤ B) :
    W.Finite ∧ W.ncard ≤ B ^ t := by
  classical
  let target (i : Fin t) := coordinateImage W i
  let (i : Fin t) : Finite (target i) := finite_coe_iff.mpr (h i).1
  let f (x : W) (i : Fin t) : target i := ⟨x.val i, ⟨x.val, x.prop, rfl⟩⟩
  have hf : Function.Injective f := fun u v he => Subtype.ext (funext fun i =>
    congrArg Subtype.val (congrFun he i))
  refine ⟨finite_coe_iff.mp (Finite.of_injective f hf), ?_⟩
  calc
    W.ncard ≤ Nat.card ((i : Fin t) → target i) := Nat.card_le_card_of_injective f hf
    _ = ∏ i, (coordinateImage W i).ncard := Nat.card_pi
    _ ≤ ∏ _ : Fin t, B := Finset.prod_le_prod' (fun i _ => (h i).2)
    _ = B ^ t := by simp

/-- At most `t` distinct coordinate equations suffice when every projection of
a partially pinned system has a bounded exceptional set. -/
theorem exists_finite_pinned_slice [Fintype K] (V : Set (Fin t → E)) (hv : V.Nonempty)
    (B : ℕ) (hpos : 0 < B) (hB : B < Fintype.card K)
    (hproj : ∀ (s : Finset (Fin t)) (a : Fin t → K) (i : Fin t),
      boundedOrCobounded (coordinateImage (pinnedPoints V s a) i) B) :
    ∃ (s : Finset (Fin t)) (a : Fin t → K),
      let W := pinnedPoints V s a
      W.Nonempty ∧ W.Finite ∧ W.ncard ≤ B ^ t := by
  classical
  have build (T : Finset (Fin t)) : ∃ (s : Finset (Fin t)) (a : Fin t → K), s ⊆ T ∧
      let W := pinnedPoints V s a
      W.Nonempty ∧ ∀ i ∈ T, (coordinateImage W i).Finite ∧ (coordinateImage W i).ncard ≤ B := by
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨∅, 0, le_rfl, by simpa [pinnedPoints] using hv, by simp⟩
    | @insert i T hi ih =>
      obtain ⟨s, a, hs, hw, hbound⟩ := ih
      let W := pinnedPoints V s a
      rcases hproj s a i with hfin | ⟨hco, hsize⟩
      · refine ⟨s, a, hs.trans (Finset.subset_insert ..), hw, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hT
        · exact hfin
        · exact hbound j hT
      · obtain ⟨c, x, hx, he⟩ := exists_base_point hco hsize hB
        let W' := pinnedPoints V (insert i s) (Function.update a i c)
        have hW : W' = W ∩ {y | y i = algebraMap K E c} :=
          insert_pin V s a i (fun hm => hi (hs hm)) c
        refine ⟨insert i s, Function.update a i c, Finset.insert_subset_insert _ hs,
          ⟨x, (show x ∈ W' from hW.symm ▸ ⟨hx, he⟩)⟩, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hT
        · have hsub : coordinateImage W' j ⊆ {algebraMap K E c} := by
            rintro _ ⟨y, hy, rfl⟩
            exact (hW ▸ hy).2
          exact ⟨(finite_singleton _).subset hsub, (ncard_le_ncard hsub).trans (by simpa using (Nat.succ_le_of_lt hpos))⟩
        · have hsub : coordinateImage W' j ⊆ coordinateImage W j :=
            image_mono (hW.symm ▸ inter_subset_left)
          exact ⟨(hbound j hT).1.subset hsub, (ncard_le_ncard hsub (hbound j hT).1).trans (hbound j hT).2⟩
  obtain ⟨s, a, _, hn, hb⟩ := build Finset.univ
  exact ⟨s, a, hn, bounded_set_of_coordinate_images (fun i => hb i (Finset.mem_univ _))⟩

end SliceGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SliceGeometryPencil
section

namespace OAI
namespace Computability
namespace VPVNP

namespace SliceGeometry

open VPVNP.Crossing VPVNP.RankQuery
open scoped Polynomial

variable {E : Type*} [Field E]

private theorem natDegree_det_le_card {q : ℕ} (M : Matrix (Fin q) (Fin q) E[X])
    (hd : ∀ i j, (M i j).natDegree ≤ 1) : M.det.natDegree ≤ q := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  apply (Polynomial.natDegree_smul_le _ _).trans
  calc
    _ ≤ ∑ i, (M (σ i) i).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _ : Fin q, 1 := Finset.sum_le_sum (fun i _ => hd (σ i) i)
    _ = _ := by simp

/-- The rank is constant away from at most `#J` parameters. This also covers
empty matrices and finite fields. -/
theorem exists_generic_rank {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J E[X]) (hd : ∀ i j, (M i j).natDegree ≤ 1) :
    ∃ (r : ℕ) (S : Finset E), S.card ≤ Fintype.card J ∧
      ∀ c ∉ S, (M.map (Polynomial.eval c)).rank = r := by
  classical
  let ρ (c : E) := (M.map (Polynomial.eval c)).rank
  have hb : BddAbove (Set.range ρ) :=
    ⟨Fintype.card J, fun _ ⟨c, h⟩ => h ▸ (M.map (Polynomial.eval c)).rank_le_card_width⟩
  obtain ⟨c₀, hc⟩ := Nat.sSup_mem (Set.range_nonempty ρ) hb
  have hmax (c : E) : ρ c ≤ ρ c₀ := hc ▸ le_csSup hb (Set.mem_range_self c)
  let e := (Fintype.equivFin I).symm
  let f := (Fintype.equivFin J).symm
  let A := (M.map (Polynomial.eval c₀)).submatrix e f
  have hr : A.rank = ρ c₀ := Matrix.rank_submatrix _ _ _
  obtain ⟨U, hu, _⟩ := exists_isolatedBasis E A.row (hr.symm.trans A.rank_eq_finrank_span_row)
  obtain ⟨V, hv, _⟩ := exists_isolatedBasis E A.col (hr.symm.trans A.rank_eq_finrank_span_cols)
  have hn := (compound_ne_zero_iff A hr U V).mpr ⟨hu, hv⟩
  let rows := e ∘ Set.powersetCard.ofFinEmbEquiv.symm U
  let cols := f ∘ Set.powersetCard.ofFinEmbEquiv.symm V
  let N := M.submatrix rows cols
  let D := N.det
  have he (c : E) : D.eval c = ((M.map (Polynomial.eval c)).submatrix rows cols).det :=
    (Polynomial.evalRingHom c).map_det N
  have hD : D ≠ 0 := by
    intro h0
    apply hn
    change ((M.map (Polynomial.eval c₀)).submatrix rows cols).det = 0
    rw [← he, h0, Polynomial.eval_zero]
  refine ⟨ρ c₀, D.roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' D).trans
    ((natDegree_det_le_card N (fun i j => hd (rows i) (cols j))).trans
      (M.map (Polynomial.eval c₀)).rank_le_card_width)), fun c h => ?_⟩
  apply le_antisymm (hmax c)
  have hdet : ((M.map (Polynomial.eval c)).submatrix rows cols).det ≠ 0 := by
    rw [← he]
    exact fun hz => h (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD).mpr hz))
  have hle := (M.map (Polynomial.eval c)).rank_submatrix_le rows cols
  rwa [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hle

/-- The strict rank comparison of two affine polynomial matrices with the same
column type holds at finitely many parameters or at all but finitely many. -/
theorem boundedOrCobounded_rank_lt {I L J : Type*} [Fintype I] [Fintype L] [Fintype J]
    (M : Matrix I J E[X]) (N : Matrix L J E[X])
    (hm : ∀ i j, (M i j).natDegree ≤ 1) (hn : ∀ i j, (N i j).natDegree ≤ 1) :
    boundedOrCobounded {c : E | (M.map (Polynomial.eval c)).rank < (N.map (Polynomial.eval c)).rank}
      (2 * Fintype.card J) := by
  classical
  obtain ⟨r, S, hs, hr⟩ := exists_generic_rank M hm
  obtain ⟨q, T, ht, hq⟩ := exists_generic_rank N hn
  let U := S ∪ T
  have hU : (U : Set E).ncard ≤ 2 * Fintype.card J := by
    rw [Set.ncard_coe_finset, two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hs ht)
  have hcmp (c : E) (hc : c ∉ U) :
      (M.map (Polynomial.eval c)).rank < (N.map (Polynomial.eval c)).rank ↔ r < q := by
    rw [hr c (fun h => hc (Finset.mem_union_left _ h)), hq c (fun h => hc (Finset.mem_union_right _ h))]
  by_cases hlt : r < q
  · right
    have hsub : {c : E | (M.map (Polynomial.eval c)).rank < (N.map (Polynomial.eval c)).rank}ᶜ ⊆ U := by
      intro c hc
      by_contra h
      exact hc ((hcmp c h).mpr hlt)
    exact ⟨U.finite_toSet.subset hsub, (Set.ncard_le_ncard hsub).trans hU⟩
  · left
    have hsub : {c : E | (M.map (Polynomial.eval c)).rank < (N.map (Polynomial.eval c)).rank} ⊆ U := by
      intro c hc
      by_contra h
      exact hlt ((hcmp c h).mp hc)
    exact ⟨U.finite_toSet.subset hsub, (Set.ncard_le_ncard hsub).trans hU⟩

end SliceGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchIncidencePowers
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open MvPolynomial

variable {r : ℕ} {A : Type*} [CommRing A]

/-- Evaluation of one reduced power at a root. -/
theorem sum_rootPowerRow (f : Fin (r+1) → A) (G a : A)
    (ha : G * a^(r+1) + ∑ i, f i * a^i.val = 0) (j : ℕ) :
    ∑ i, rootPowerRow f G j i * a^i.val = (G*a)^j := by
  induction j with
  | zero => simp [rootPowerRow, Fin.sum_univ_succ]
  | succ j ih =>
    let v := rootPowerRow f G j
    have hs : (∑ i : Fin (r+1), (Fin.cons (α := fun _ => A) 0 (fun k => G * v k.castSucc) i) * a^i.val) =
        (G*a) * ∑ k : Fin r, v k.castSucc * a^k.val := by
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ, Fin.val_succ, pow_succ]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [rootPowerRow, sub_mul, Finset.sum_sub_distrib]
    change _ - ∑ i, v (Fin.last r) * f i * a^i.val = _
    rw [hs]
    have hl : ∑ i, v (Fin.last r) * f i * a^i.val = v (Fin.last r) * ∑ i, f i * a^i.val := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc ..
    rw [hl, eq_neg_of_add_eq_zero_left ((add_comm ..).trans ha), mul_neg, sub_neg_eq_add]
    rw [pow_succ' (G*a), ← ih, Fin.sum_univ_castSucc]
    change _ = G*a * ((∑ k : Fin r, v k.castSucc * a^k.val) + v (Fin.last r)*a^r)
    ring

/-- Remainder coefficients commute with specialization of the input coefficients. -/
theorem map_rootPowerRow {S : Type*} [CommRing S] (g : A →+* S)
    (f : Fin (r+1) → A) (G : A) (j : ℕ) (i : Fin (r+1)) :
    g (rootPowerRow f G j i) = rootPowerRow (g ∘ f) (g G) j i := by
  induction j generalizing i with
  | zero => exact Fin.cases (by simp [rootPowerRow]) (fun k => by simp [rootPowerRow]) i
  | succ j ih =>
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [rootPowerRow, ih]

/-- A `j`th remainder coefficient has total degree at most `j*d` when
each input coefficient has degree at most `d`. -/
theorem degree_rootPowerRow {σ K : Type*} [Field K] (f : Fin (r+1) → MvPolynomial σ K)
    (G : MvPolynomial σ K) (d : ℕ) (hf : ∀ i, (f i).totalDegree ≤ d) (hG : G.totalDegree ≤ d)
    (j : ℕ) (i : Fin (r+1)) : (rootPowerRow f G j i).totalDegree ≤ j*d := by
  induction j generalizing i with
  | zero => exact Fin.cases (by simp [rootPowerRow]) (fun k => by simp [rootPowerRow]) i
  | succ j ih =>
    rw [rootPowerRow, Nat.succ_mul]
    apply (totalDegree_sub ..).trans (max_le ?_ ?_)
    · refine Fin.cases (by simp) (fun k => ?_) i
      simpa only [Fin.cons_succ, Nat.add_comm (j*d) d] using
        (totalDegree_mul G _).trans (Nat.add_le_add hG (ih k.castSucc))
    · exact (totalDegree_mul ..).trans (Nat.add_le_add (ih _) (hf _))

end Branch.Incidence

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchIncidenceProducts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open MvPolynomial

variable {h r k : ℕ} {A : Type*} [CommRing A]

/-- These coefficient slots commute with every specialization. -/
theorem map_monomialSlot {S : Type*} [CommRing S] (g : A →+* S) (w G : A)
    (f : Fin (r+1) → A) (u : Fin (h+1) → Fin (k+1)) (l : Fin h → Fin (r+1)) :
    g (monomialSlot w G f u l) = monomialSlot (g w) (g G) (g ∘ f) u l := by
  simp [monomialSlot, map_rootPowerRow]

/-- The sum of all evaluated slots is the original monomial multiplied by
one common power `G^(h*k)`, independent of the monomial exponents. -/
theorem sum_monomialSlot (w G : A) (f : Fin (r+1) → A) (u : Fin (h+1) → Fin (k+1))
    (a : Fin h → A) (ha : ∀ i, G * (a i)^(r+1) + ∑ l, f l * (a i)^l.val = 0) :
    (∑ l : Fin h → Fin (r+1), monomialSlot w G f u l * ∏ i, (a i)^(l i).val) =
      G^(h*k) * ∏ j, (Fin.cons (α := fun _ => A) w a j)^(u j).val := by
  have hsingle (i : Fin h) :
      (∑ l, (G^(k-(u i.succ).val) * rootPowerRow f G (u i.succ).val l) * (a i)^l.val) =
        G^k * (a i)^(u i.succ).val := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [sum_rootPowerRow f G (a i) (ha i), mul_pow, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (Nat.le_of_lt_succ (u i.succ).isLt)]
  let t (i : Fin h) (l : Fin (r+1)) := G^(k-(u i.succ).val) * rootPowerRow f G (u i.succ).val l * (a i)^l.val
  have hs (l : Fin h → Fin (r+1)) : monomialSlot w G f u l * ∏ i, (a i)^(l i).val =
      w^(u 0).val * ∏ i, t i (l i) := by
    rw [monomialSlot, mul_assoc, ← Finset.prod_mul_distrib]
  simp only [hs, ← Finset.mul_sum, ← Fintype.prod_sum]
  change w^(u 0).val * (∏ i, ∑ l, t i l) = _
  have ht (i : Fin h) : ∑ l, t i l = G^k * (a i)^(u i.succ).val := hsingle i
  simp only [ht, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [← pow_mul, Nat.mul_comm k h]
  ac_rfl

/-- If the defining graph functions are affine-linear, every coefficient slot
has total degree at most `(h+1)*k` in graph coordinates. -/
theorem degree_monomialSlot {I K : Type*} [Field K] (w G : MvPolynomial I K)
    (f : Fin (r+1) → MvPolynomial I K) (hw : w.totalDegree ≤ 1) (hG : G.totalDegree ≤ 1)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (u : Fin (h+1) → Fin (k+1)) (l : Fin h → Fin (r+1)) :
    (monomialSlot w G f u l).totalDegree ≤ (h+1)*k := by
  have hp (p : MvPolynomial I K) (b : ℕ) (hp : p.totalDegree ≤ 1) : (p^b).totalDegree ≤ b := by
    exact (totalDegree_pow p b).trans (by simpa using Nat.mul_le_mul_left b hp)
  have hterm (i : Fin h) :
      (G^(k-(u i.succ).val) * rootPowerRow f G (u i.succ).val (l i)).totalDegree ≤ k := by
    have he := (totalDegree_mul ..).trans (Nat.add_le_add (hp G (k-(u i.succ).val) hG)
      (degree_rootPowerRow f G 1 hf hG (u i.succ).val (l i)))
    simpa [Nat.sub_add_cancel (Nat.le_of_lt_succ (u i.succ).isLt)] using he
  have hprod : (∏ i, G^(k-(u i.succ).val) * rootPowerRow f G (u i.succ).val (l i)).totalDegree ≤ ∑ _ : Fin h, k := (totalDegree_finsetProd ..).trans (Finset.sum_le_sum fun i _ => hterm i)
  have he := (totalDegree_mul ..).trans (Nat.add_le_add ((hp _ _ hw).trans (Nat.le_of_lt_succ (u 0).isLt)) hprod)
  simpa [monomialSlot, Nat.succ_mul, Nat.add_comm] using he

end Branch.Incidence

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveSeparable
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial
open scoped BigOperators Matrix

private theorem scalar_chain_rule {F L ι : Type*} [Field F] [Field L] [Algebra F L]
    [Fintype ι] (D : Derivation F L L) (x : ι → L) (p : MvPolynomial ι F) :
    D (aeval x p) = ∑ i, aeval x (pderiv i p) * D (x i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, D.leibniz, pderiv_mul, pderiv_X, map_add, smul_eq_mul,
      add_mul, Finset.sum_add_distrib, hp]
    simp [Pi.single_apply, apply_ite, mul_assoc, mul_left_comm, Finset.mul_sum, add_comm]

/-- At a root of a generically nonsingular square system, the field generated
by the root coordinates is finite separable over the coefficient field.
In (9.1) the coefficient field is the rational function field in `t`. -/
theorem finite_separable_of_nonsingular_system {F L ι : Type*}
    [Field F] [Field L] [Algebra F L] [Fintype ι] [DecidableEq ι]
    (g : ι → MvPolynomial ι F) (x : ι → L)
    (hgen : IntermediateField.adjoin F (Set.range x) = ⊤)
    (hzero : ∀ i, aeval x (g i) = 0)
    (hjac : (Matrix.of fun i j => aeval x (pderiv j (g i))).det ≠ 0) :
    FiniteDimensional F L ∧ Algebra.IsSeparable F L := by
  classical
  have annihilates (D : Derivation F L L) (a : L) : D a = 0 := by
    let J := Matrix.of fun i j => aeval x (pderiv j (g i))
    have hdx : D ∘ x = 0 := by
      apply Matrix.eq_zero_of_mulVec_eq_zero (M := J) hjac
      funext i
      change (∑ j, aeval x (pderiv j (g i)) * D (x j)) = 0
      rw [← scalar_chain_rule, hzero, map_zero]
    have ha : a ∈ IntermediateField.adjoin F (Set.range x) := hgen ▸ trivial
    refine IntermediateField.adjoin_induction F (p := fun b _ => D b = 0)
      (fun b hb => ?_) (D.map_algebraMap) (fun b c _ _ hb hc => ?_)
      (fun b _ hb => ?_) (fun b c _ _ hb hc => ?_) ha
    · obtain ⟨i, rfl⟩ := hb
      exact congrFun hdx i
    · rw [map_add, hb, hc, add_zero]
    · rw [D.leibniz_inv, hb, smul_zero]
    · rw [D.leibniz, hb, hc, smul_zero, smul_zero, add_zero]
  have : Algebra.FormallyUnramified F L := by
    constructor
    suffices (⊤ : Submodule L (KaehlerDifferential F L)) ≤ ⊥ from
      (subsingleton_iff_forall_eq 0).mpr fun a => this trivial
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    apply (Module.forall_dual_apply_eq_zero_iff L _).mp
    intro φ
    exact annihilates (φ.compDer (KaehlerDifferential.D F L)) a
  have : Algebra.EssFiniteType F L := IntermediateField.fg_top_iff.mp
    ⟨Finset.univ.image x, by simpa using hgen⟩
  exact ⟨Algebra.FormallyUnramified.finite_of_free F L, Algebra.FormallyUnramified.isSeparable F L⟩

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MonicGraphRelation
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

private theorem eval_split {E S : Type*} [Field E] [CommRing S] [Algebra E S] {m : ℕ}
    (Q : Fin m → S) (T : S) (W : MvPolynomial (Fin (m + 1)) E) :
    Polynomial.eval₂ (aeval Q).toRingHom T (finSuccEquiv E m W) = aeval (Fin.cons T Q) W := by
  have he : (Polynomial.eval₂RingHom (aeval Q).toRingHom T).comp (finSuccEquiv E m).toRingHom =
      (aeval (Fin.cons T Q)).toRingHom := by
    apply ringHom_ext
    · intro c
      simp [finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [finSuccEquiv_X_zero]
      · simp [finSuccEquiv_X_succ]
  exact DFunLike.congr_fun he W

/-- If `Q` are algebraically independent and `T` is integral over their image
algebra, every nonzero relation in `(T,Q)` has a monic divisor which is itself a
relation. The divisor has no larger total degree, including in positive characteristic. -/
theorem monic_relation_of_relation {E S : Type*} [Field E] [CommRing S] [IsDomain S]
    [Algebra E S] {m : ℕ} (Q : Fin m → S) (T : S)
    (hinj : Function.Injective (aeval Q : MvPolynomial (Fin m) E →ₐ[E] S))
    (hint : IsIntegral (aeval Q : MvPolynomial (Fin m) E →ₐ[E] S).range T)
    (W : MvPolynomial (Fin (m + 1)) E) (hW : W ≠ 0) (hzero : aeval (Fin.cons T Q) W = 0) :
    ∃ U : MvPolynomial (Fin (m + 1)) E, (finSuccEquiv E m U).Monic ∧
      aeval (Fin.cons T Q) U = 0 ∧ U ∣ W ∧ U.totalDegree ≤ W.totalDegree := by
  let B := MvPolynomial (Fin m) E
  let φ : B →ₐ[E] S := aeval Q
  let : Algebra B S := φ.toRingHom.toAlgebra
  let : Module.IsTorsionFree B S := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  let e := AlgEquiv.ofInjective φ hinj
  have hInt : IsIntegral B T := (e.toRingEquiv.isIntegral_iff (by rfl) T).mpr hint
  let P := minpoly B T
  let split := finSuccEquiv E m
  have hroot : Polynomial.aeval T (split W) = 0 := (eval_split Q T W).trans hzero
  have hdiv : P ∣ split W := minpoly.isIntegrallyClosed_dvd hInt hroot
  have hmon : P.Monic := minpoly.monic hInt
  have hdvd : split.symm P ∣ W := by simpa using (map_dvd split.symm hdiv)
  refine ⟨split.symm P, ?_, ?_, hdvd, totalDegree_le_of_dvd_of_isDomain hdvd hW⟩
  · change (split (split.symm P)).Monic
    simpa using hmon
  · rw [← eval_split]
    change Polynomial.aeval T (split (split.symm P)) = 0
    rw [split.apply_symm_apply]
    exact minpoly.aeval B T

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchGrid
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Finset MvPolynomial

/-- A nonzero polynomial has a nonzero value on a grid of side greater than its degree. -/
theorem exists_grid_eval_ne_zero {R : Type*} [CommRing R] [IsDomain R] {h : ℕ}
    {P : MvPolynomial (Fin h) R} (hP : P ≠ 0) (S : Finset R) (hS : P.totalDegree < S.card) :
    ∃ x : Fin h → R, (∀ i, x i ∈ S) ∧ eval x P ≠ 0 := by
  classical
  by_contra! hvan
  have hfilter : (Fintype.piFinset fun _ : Fin h ↦ S).filter (fun x ↦ eval x P = 0) =
      Fintype.piFinset fun _ : Fin h ↦ S := by
    apply filter_true_of_mem
    intro x hx
    exact hvan x (Fintype.mem_piFinset.mp hx)
  have hz := schwartz_zippel_totalDegree hP S
  rw [hfilter, Fintype.card_piFinset] at hz
  have hc : (0 : ℚ≥0) < S.card := by exact_mod_cast Nat.zero_lt_of_lt hS
  have hn : (S.card : ℚ≥0) ^ h ≠ 0 := pow_ne_zero _ hc.ne'
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
    div_self hn] at hz
  have := (le_div_iff₀ hc).mp hz
  norm_cast at this
  omega

/-- One constant tuple avoids all the specified hypersurfaces simultaneously, including
hypersurfaces with coefficients in an extension of the finite field of constants. -/
theorem exists_constants_avoiding {E R : Type*} [Field E] [Fintype E] [Field R]
    (ι : E →+* R) {h k : ℕ} (P : Fin k → MvPolynomial (Fin h) R) (hne : ∀ j, P j ≠ 0)
    (hsize : (∑ j, (P j).totalDegree) < Fintype.card E) :
    ∃ x : Fin h → E, ∀ j, eval (ι ∘ x) (P j) ≠ 0 := by
  classical
  let S := Finset.univ.map ⟨ι, ι.injective⟩
  let Q := ∏ j, P j
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hne j
  have hdeg : Q.totalDegree < S.card := by
    apply lt_of_le_of_lt (MvPolynomial.totalDegree_finsetProd ..)
    simpa [S] using hsize
  obtain ⟨y, hy, hyQ⟩ := exists_grid_eval_ne_zero hQ S hdeg
  have hy' : ∀ i, ∃ a : E, ι a = y i := by
    intro i
    simpa [S] using hy i
  choose x hx using hy'
  refine ⟨x, fun j ↦ ?_⟩
  have he : ι ∘ x = y := funext hx
  rw [he]
  rw [show Q = ∏ j, P j from rfl, map_prod, Finset.prod_ne_zero_iff] at hyQ
  exact hyQ j (mem_univ j)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.GrammarLabels
section

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial ParseGrammar

variable {V H R : Type*} {n m : ℕ}

variable [Fintype V] [Fintype H]

/-- Count all scalar labels, keeping the split index of each layer explicit. -/
theorem card_grammarLabel (n : ℕ) : Fintype.card (GrammarLabel V H n) =
    Fintype.card H * Fintype.card V + (∑ d : Fin n, d.val) * Fintype.card H ^ 3 := by
  simp only [GrammarLabel, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod,
    Fintype.card_fin, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun d _ ↦ by ring

/-- Substituting the scalar labels commutes with evaluation at each state. -/
theorem ParseGrammar.specialize_universalGrammar [CommRing R] (G : ParseGrammar R V H n)
    (d : Fin n) (h : H) :
    MvPolynomial.map G.specializeLabels ((universalGrammar V H n).eval d h) = G.eval d h := by
  symm
  apply G.eval_eq_of_recurrence
    (fun d h ↦ MvPolynomial.map G.specializeLabels ((universalGrammar V H n).eval d h))
  · intro d h hd
    rw [eval_terminal _ hd]
    simp [universalGrammar, specializeLabels, labelValue]
  · intro d h hd
    rw [eval_binary _ hd]
    simp [universalGrammar, specializeLabels, labelValue]

/-- Specialization of every formal coefficient of the universal grammar. -/
theorem ParseGrammar.specialize_coefficient [CommRing R] (G : ParseGrammar R V H n)
    (d : Fin n) (h : H) (e : V →₀ ℕ) :
    G.specializeLabels (((universalGrammar V H n).eval d h).coeff e) = (G.eval d h).coeff e := by
  rw [← coeff_map, G.specialize_universalGrammar]

omit [Fintype V] [Fintype H] in
/-- Each tree uses one label per terminal leaf and one per binary internal vertex. -/
theorem universalGrammar_weight_isHomogeneous (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    ((universalGrammar V H n).weight d h p).IsHomogeneous (2 * d.val + 1) := by
  induction d using (measure (fun d : Fin n ↦ d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero =>
      cases p with
      | leaf v =>
        rw [weight_leaf]
        exact isHomogeneous_X ℤ (.inl (h, v) : GrammarLabel V H n)
    | succ k =>
      cases p with
      | node b i j l r =>
        let d : Fin n := ⟨k + 1, hk⟩
        rw [weight_node]
        have hl := ih (leftDegree d b) (leftDegree_lt d b) i l
        have hr := ih (rightDegree d b) (rightDegree_lt d b) j r
        have hb := isHomogeneous_X ℤ (.inr ⟨d, h, b, i, j⟩ : GrammarLabel V H n)
        convert (hb.mul hl).mul hr using 1
        · rfl
        · have := split_degrees d b
          change 2 * d.val + 1 = _
          omega

/-- Reading any coefficient in the input variables leaves a homogeneous polynomial
in the production labels. -/
theorem universalGrammar_coeff_isHomogeneous (d : Fin n) (h : H) (e : V →₀ ℕ) :
    (((universalGrammar V H n).eval d h).coeff e).IsHomogeneous (2 * d.val + 1) := by
  rw [eval_eq_sum, coeff_sum]
  refine IsHomogeneous.sum _ _ _ fun p _ ↦ ?_
  rw [coeff_C_mul]
  let P : MvPolynomial V ℤ := (p.leaves.map X).prod
  have hcoeff : ((p.leaves.map (X (R := MvPolynomial (GrammarLabel V H n) ℤ))).prod).coeff e =
      C (P.coeff e) := by
    rw [← coeff_map]
    simp only [P, map_list_prod, List.map_map, Function.comp_def, MvPolynomial.map_X]
  rw [hcoeff]
  simpa using (universalGrammar_weight_isHomogeneous d h p).mul
    (isHomogeneous_C (GrammarLabel V H n) (P.coeff e))

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ParseQuery
section

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

open MvPolynomial
variable {V R H : Type*} {n m : ℕ} [CommSemiring R]

/-- A list of terminals contributes one copy of each listed variable. -/
theorem list_prod_X_eq_monomial (l : List V) :
    (l.map (X (R := R))).prod =
      monomial ((l.map (fun v ↦ Finsupp.single v 1)).sum) 1 := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, X, MvPolynomial.monomial_mul, one_mul]

variable [Fintype V] [Fintype H]
open scoped Classical

end ParseGrammar

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ParseHistogram
section

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

open MvPolynomial

variable {V H : Type*} {n m : ℕ}

/-- Every occurrence contributes its own label, and multiplication adds the occurrences. -/
theorem universalGrammar_weight_eq_histogram (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    (universalGrammar V H n).weight d h p = monomial (histogram d h p) (1 : ℤ) := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero =>
      cases p with
      | leaf v =>
        rw [histogram, weight_leaf]
        rfl
    | succ k =>
      cases p with
      | node b i j l r =>
        let d : Fin n := ⟨k + 1, hk⟩
        rw [histogram, weight_node,
          ih (leftDegree d b) (leftDegree_lt d b) i l,
          ih (rightDegree d b) (rightDegree_lt d b) j r]
        simp [universalGrammar, X, d]

end ParseGrammar

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.Model
section

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

/-- Taking the homogeneous component first gives the same coefficient vector. -/
theorem coeffVector_homogeneousComponent {σ K : Type*} [CommSemiring K] (d : ℕ)
    (p : MvPolynomial σ K) : coeffVector d (homogeneousComponent d p) = coeffVector d p := by
  funext i
  simp only [coeffVector, coeff_homogeneousComponent, i.property, ite_true]

/-- Scalar extension on coefficient vectors is pointwise. -/
theorem coeffVector_map {σ K E : Type*} [CommSemiring K] [CommSemiring E] (d : ℕ)
    (h : K →+* E) (p : MvPolynomial σ K) :
    coeffVector d (map h p) = h ∘ coeffVector d p := by
  funext i
  exact coeff_map h _ _

/-- Polynomial maps send a point of a closure into the closure of the image. -/
theorem imageClosure_polynomial {ι κ K : Type*} [Field K] {S : Set (ι → K)}
    {x : ι → K} (hx : x ∈ imageClosure S) (f : κ → MvPolynomial ι K) :
    (fun i => eval x (f i)) ∈ imageClosure ((fun y i => eval y (f i)) '' S) := by
  intro q hq
  have pullback (y : ι → K) : eval y (eval₂ C f q) = eval (fun i => eval y (f i)) q := by
    rw [eval_eval₂]
    have h : (eval y).comp C = RingHom.id K := by ext; simp
    rw [h, eval₂_id]
  rw [← pullback]
  exact hx _ fun y hy => (pullback y).trans (hq _ ⟨y, hy, rfl⟩)

/-- A gate bound on the minimum is equivalent to the full image-closure condition. -/
theorem borderSize_le_iff {σ F : Type*} [Field F] {d s : ℕ} {p : MvPolynomial σ F} :
    borderSize d p ≤ s ↔ BorderApprox d s p := by
  classical
  rw [borderSize, Nat.find_le_iff]
  exact ⟨fun ⟨_, hm, h⟩ => geometricApprox_mono h hm, fun h => ⟨s, le_rfl, h⟩⟩

/-- The minimum is attained as a closure condition. -/
theorem borderSize_spec {σ F : Type*} [Field F] (d : ℕ) (p : MvPolynomial σ F) :
    BorderApprox d (borderSize d p) p := borderSize_le_iff.mp le_rfl

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.GrammarSize
section

namespace OAI
namespace Computability
namespace VPVNP

open ParseGrammar

variable (V H : Type*) [Fintype V] [Fintype H]

/-- Number of ordered parses with fixed root state. -/
theorem card_orderedParse (d : ℕ) : Fintype.card (OrderedParse V H d) =
    catalan d * Fintype.card H ^ (2 * d) * Fintype.card V ^ (d + 1) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero => simpa using Fintype.card_congr (OrderedParse.leafEquiv (V := V) (H := H))
    | succ d =>
      rw [Fintype.card_congr (OrderedParse.nodeEquiv (V := V) (H := H) d),
        Fintype.card_sigma, catalan_succ, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      have hsplit : b.val ≤ d := Nat.le_of_lt_succ b.isLt
      simp only [Fintype.card_prod, ih b.val b.isLt, ih (d - b.val) (by omega)]
      have hs : 2 * (d + 1) = 2 * b.val + 2 * (d - b.val) + 1 + 1 := by omega
      have hv : d + 1 + 1 = (b.val + 1) + (d - b.val + 1) := by omega
      simp only [hs, hv, pow_add, pow_one]
      ring

/-- The shape count at layer `d` is at most `4 ^ d`. -/
theorem catalan_le_four_pow (d : ℕ) : catalan d ≤ 4 ^ d := by
  rw [catalan_eq_centralBinom_div]
  exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow d)

/-- A bound on the number of parses prior to imposing a coefficient query. -/
theorem card_orderedParse_le (d : ℕ) : Fintype.card (OrderedParse V H d) ≤
    4 ^ d * Fintype.card H ^ (2 * d) * Fintype.card V ^ (d + 1) := by
  rw [card_orderedParse]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (catalan_le_four_pow d))

/-- The grammar has polynomially many scalar labels in the variable count, the
state count and the degree cutoff. -/
theorem card_grammarLabel_le (n : ℕ) : Fintype.card (GrammarLabel V H n) ≤
    Fintype.card H * Fintype.card V + n ^ 2 * Fintype.card H ^ 3 := by
  rw [card_grammarLabel]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  calc
    (∑ d : Fin n, d.val) ≤ ∑ _ : Fin n, n := Finset.sum_le_sum fun d _ => d.isLt.le
    _ = n ^ 2 := by simp [pow_two]

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseTable
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseTable

open MvPolynomial VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {V H : Type*} [Fintype V] [Fintype H]

/-- Every coefficient polynomial has degree at most the number of nodes in its parses. -/
theorem coordinate_degree {n : ℕ} (d : Fin n) (h : H) (e : V →₀ ℕ) :
    (coordinate d h e).totalDegree ≤ 2 * d.val + 1 :=
  (universalGrammar_coeff_isHomogeneous d h e).totalDegree_le

/-- Every parse with the requested leaf exponents contributes exactly its label monomial. -/
theorem coordinate_eq_sum {n : ℕ} (d : Fin n) (h : H) (e : V →₀ ℕ) :
    coordinate d h e =
      ∑ p : OrderedParse V H d.val,
        if (p.leaves.map (fun i => Finsupp.single i 1)).sum = e then
          monomial (histogram d h p) (1 : ℤ) else 0 := by
  classical
  rw [coordinate, eval_eq_sum, coeff_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_C_mul, list_prod_X_eq_monomial, coeff_monomial, universalGrammar_weight_eq_histogram]
  split_ifs <;> simp_all

/-- The coefficients count parses, so their absolute values sum to at most the number of
labelled parse trees. This gives the logarithmic coefficient norm bound in Lemma 2.2. -/
theorem coordinate_norm_le {n : ℕ} (d : Fin n) (h : H) (e : V →₀ ℕ) :
    ∑ a ∈ (coordinate d h e).support, |(coordinate d h e).coeff a| ≤
      ((4 ^ d.val * Fintype.card H ^ (2 * d.val) * Fintype.card V ^ (d.val + 1) : ℕ) : ℤ) := by
  classical
  have hpos (a) : 0 ≤ (coordinate d h e).coeff a := by
    rw [coordinate_eq_sum, coeff_sum]
    apply Finset.sum_nonneg
    intro p _
    split_ifs <;> simp [coeff_monomial, apply_ite]
  have hval : (eval (fun _ => (1 : ℤ))) (coordinate d h e) =
      ∑ a ∈ (coordinate d h e).support, |(coordinate d h e).coeff a| := by
    simp [eval_eq, abs_of_nonneg (hpos _)]
  rw [← hval, coordinate_eq_sum, map_sum]
  calc
    _ ≤ ∑ _ : OrderedParse V H d.val, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro p _
      split_ifs <;> simp [eval_monomial]
    _ ≤ _ := by simpa using (Int.ofNat_le.mpr (card_orderedParse_le V H d.val))

/-- The table uses polynomially many parameters in the arity, size and output degree. -/
theorem parameter_count_le (V : Type*) [Fintype V] (k s : ℕ) :
    Fintype.card (GrammarLabel V (State V s) (k + 1)) ≤
      (Fintype.card V + s + 1) * Fintype.card V +
        (k + 1) ^ 2 * (Fintype.card V + s + 1) ^ 3 := by
  simpa only [State, Fintype.card_fin] using card_grammarLabel_le V (State V s) (k + 1)

/-- Every degree-component vector attainable with at most `s` gates has one simultaneous
parameter assignment to the universal table. This includes circuits with arbitrary constants. -/
theorem circuitImage_subset {K : Type*} [Field K] (V : Type*) [Fintype V] (k s : ℕ) :
    circuitImage K V (k + 1) s ⊆
      Set.range (fun v : GrammarLabel V (State V s) (k + 1) → K =>
        fun e => eval₂ (Int.castRingHom K) v (table V k s e)) := by
  rintro y ⟨m, hm, c, rfl⟩
  obtain ⟨g, hg⟩ := c.exists_parseGrammar_fin (k + 1) (Fintype.card V + s + 1) (by omega)
  refine ⟨g.labelValue, funext fun e => ?_⟩
  change g.specializeLabels (((universalGrammar V (State V s) (k+1)).eval (Fin.last k) 0).coeff e.val)
    = c.polynomial.coeff e.val
  rw [g.specialize_coefficient]
  have h : g.eval (Fin.last k) 0 = homogeneousComponent (k + 1) c.polynomial :=
    hg (Fin.last k)
  exact (congrArg (fun p : MvPolynomial V K => p.coeff e.val) h).trans
    (congrFun (coeffVector_homogeneousComponent (k + 1) c.polynomial) e)

/-- A border-size bound places the whole coefficient vector in the table's image closure. -/
theorem geometricApprox_mem_tableClosure {K : Type*} [Field K] (V : Type*) [Fintype V]
    {k s : ℕ} {p : MvPolynomial V K} (hp : geometricApprox (k + 1) s p) :
    coeffVector (k + 1) p ∈ imageClosure (Set.range
      (fun v : GrammarLabel V (State V s) (k + 1) → K =>
        fun e => eval₂ (Int.castRingHom K) v (table V k s e))) :=
  imageClosure_mono (circuitImage_subset V k s) hp

end ParseTable

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.PolynomialBounds
section

namespace OAI
namespace Computability
namespace VPVNP

namespace PolynomiallyBounded

variable {f g : ℕ → ℕ}

/-- An eventual upper estimate by a polynomially bounded function suffices. -/
theorem of_eventually_le (hg : PolynomiallyBounded g) (N : ℕ)
    (h : ∀ n ≥ N, f n ≤ g n) : PolynomiallyBounded f := by
  obtain ⟨A, d, M, hM⟩ := hg
  refine ⟨A, d, max N M, fun n hn => ?_⟩
  exact (h n ((le_max_left ..).trans hn)).trans (hM n ((le_max_right ..).trans hn))

theorem of_le (hg : PolynomiallyBounded g) (h : ∀ n, f n ≤ g n) : PolynomiallyBounded f :=
  hg.of_eventually_le 0 fun n _ => h n

theorem const (c : ℕ) : PolynomiallyBounded (fun _ => c) :=
  ⟨c, 0, 0, fun _ _ => by simp⟩

theorem id : PolynomiallyBounded (fun n => n) :=
  ⟨1, 1, 0, fun _ _ => by simp⟩

theorem add (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => f n + g n) := by
  obtain ⟨A, a, N, hA⟩ := hf
  obtain ⟨B, b, M, hB⟩ := hg
  refine ⟨A + B, max a b, max 1 (max N M), fun n hn => ?_⟩
  have hn₁ : 1 ≤ n := (le_max_left ..).trans hn
  have hN : N ≤ n := (le_max_left ..).trans ((le_max_right ..).trans hn)
  have hM : M ≤ n := (le_max_right ..).trans ((le_max_right ..).trans hn)
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · exact (hA n hN).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn₁ (le_max_left ..)))
  · exact (hB n hM).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn₁ (le_max_right ..)))

theorem mul (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => f n * g n) := by
  obtain ⟨A, a, N, hA⟩ := hf
  obtain ⟨B, b, M, hB⟩ := hg
  refine ⟨A * B, a + b, max N M, fun n hn => ?_⟩
  calc
    f n * g n ≤ (A * n ^ a) * (B * n ^ b) :=
      Nat.mul_le_mul (hA n ((le_max_left ..).trans hn)) (hB n ((le_max_right ..).trans hn))
    _ = (A * B) * n ^ (a + b) := by rw [pow_add]; ac_rfl

theorem pow (hf : PolynomiallyBounded f) (b : ℕ) :
    PolynomiallyBounded (fun n => f n ^ b) := by
  obtain ⟨A, a, N, hA⟩ := hf
  exact ⟨A ^ b, a * b, N, fun n hn =>
    by simpa only [mul_pow, pow_mul] using Nat.pow_le_pow_left (hA n hn) b⟩

/-- Absorb the finite initial segment of a bounded function into its leading constant. -/
theorem exists_global_bound (hf : PolynomiallyBounded f) :
    ∃ A d : ℕ, ∀ n, f n ≤ A * (n + 1) ^ d := by
  obtain ⟨A, d, N, hA⟩ := hf
  let B := ∑ i ∈ Finset.range N, f i
  refine ⟨A + B, d, fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact (hA n hn).trans (Nat.mul_le_mul (Nat.le_add_right ..)
      (Nat.pow_le_pow_left (Nat.le_succ _) d))
  · have hB : f n ≤ B := Finset.single_le_sum (fun i _ => Nat.zero_le (f i))
      (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))
    exact hB.trans ((Nat.le_add_left B A).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))))

end PolynomiallyBounded

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.LogBounds
section

namespace OAI
namespace Computability
namespace VPVNP

namespace PolynomiallyBounded

variable {f g : ℕ → ℕ}

theorem clog (hf : PolynomiallyBounded f) :
    PolynomiallyBounded (fun n => Nat.clog 2 (f n)) :=
  hf.of_le fun _ => Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

theorem clog_mul (hf : PolynomiallyBounded (fun n => Nat.clog 2 (f n)))
    (hg : PolynomiallyBounded (fun n => Nat.clog 2 (g n))) :
    PolynomiallyBounded (fun n => Nat.clog 2 (f n * g n)) := by
  refine (hf.add hg).of_le fun n => Nat.clog_le_of_le_pow ?_
  change f n * g n ≤ 2 ^ (Nat.clog 2 (f n) + Nat.clog 2 (g n))
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)

theorem clog_add (hf : PolynomiallyBounded (fun n => Nat.clog 2 (f n)))
    (hg : PolynomiallyBounded (fun n => Nat.clog 2 (g n))) :
    PolynomiallyBounded (fun n => Nat.clog 2 (f n + g n)) := by
  refine ((hf.add hg).add (PolynomiallyBounded.const 1)).of_le fun n => Nat.clog_le_of_le_pow ?_
  let e := Nat.clog 2 (f n) + Nat.clog 2 (g n)
  have h₁ : f n ≤ 2 ^ e := (Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have h₂ : g n ≤ 2 ^ e := (Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  change f n + g n ≤ 2 ^ (e + 1)
  rw [pow_succ, Nat.mul_two]
  exact Nat.add_le_add h₁ h₂

theorem clog_pow (hf : PolynomiallyBounded (fun n => Nat.clog 2 (f n)))
    (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => Nat.clog 2 (f n ^ g n)) := by
  refine (hf.mul hg).of_le fun n => Nat.clog_le_of_le_pow ?_
  change f n ^ g n ≤ 2 ^ (Nat.clog 2 (f n) * g n)
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

end PolynomiallyBounded

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchSpecializationRelations
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace BranchSpecialization

open MvPolynomial
open scoped Matrix

/-- Substitution followed by coefficient reduction gives the reduced matrix. -/
theorem relationMatrix_map {ι σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (Y : ι → MvPolynomial σ R) (d D : ℕ) :
    relationMatrix (fun i => map f (Y i)) d D = (relationMatrix Y d D).map f := by
  ext a b
  simp only [relationMatrix, Matrix.map_apply, Finsupp.prod]
  rw [← coeff_map, map_prod]
  simp only [map_pow]

/-- Reduction of the evaluation point gives the reduced row of monomial values. -/
theorem pointRow_map {ι R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (c : ι → R) (D : ℕ) :
    pointRow (f ∘ c) D = f ∘ pointRow c D := by
  funext b
  simp [pointRow, Finsupp.prod, map_prod]

/-- The annihilator of the kernel is the row space, written using explicit row weights. -/
theorem rowExpression_iff {m n K : Type*} [Fintype m] [Fintype n] [Field K]
    (A : Matrix m n K) (u : n → K) :
    (∃ w : m → K, w ᵥ* A = u) ↔ ∀ v : n → K, A *ᵥ v = 0 → u ⬝ᵥ v = 0 := by
  classical
  constructor
  · rintro ⟨w, rfl⟩ v hv
    rw [← Matrix.dotProduct_mulVec, hv, dotProduct_zero]
  · intro h
    let φ : (n → K) →ₗ[K] K := ∑ i, u i • LinearMap.proj i
    have hφ (v : n → K) : φ v = u ⬝ᵥ v := by
      simp [φ, dotProduct, LinearMap.sum_apply]
    have hm : φ ∈ LinearMap.range A.mulVecLin.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      exact fun v hv => (hφ v).trans (h v hv)
    obtain ⟨ψ, hψ⟩ := hm
    let w (i : m) := ψ (fun j => if i = j then 1 else 0)
    refine ⟨w, ?_⟩
    funext j
    have he := DFunLike.congr_fun hψ (Pi.single j 1)
    change ψ (A *ᵥ Pi.single j 1) = φ (Pi.single j 1) at he
    rw [Matrix.mulVec_single_one, hφ, dotProduct_single_one] at he
    rw [LinearMap.pi_apply_eq_sum_univ] at he
    simpa only [Matrix.vecMul, dotProduct, w, smul_eq_mul, Matrix.col_apply, mul_comm] using he

private theorem equation_eval {ι K : Type*} [Finite ι] [CommSemiring K] {D : ℕ}
    (c : ι → K) (v : BoundedMonomial ι D → K) :
    eval c (equation v) = pointRow c D ⬝ᵥ v := by
  simp only [equation, map_sum, eval_monomial, pointRow, dotProduct, mul_comm]

private theorem equation_aeval {ι σ K : Type*} [Finite ι] [CommSemiring K] {D : ℕ}
    (Y : ι → MvPolynomial σ K) (v : BoundedMonomial ι D → K) :
    aeval Y (equation v) = ∑ b, v b • (b.val.prod fun i e => Y i ^ e) := by
  simp only [equation, map_sum, aeval_monomial, smul_eq_C_mul, algebraMap_eq]

private theorem equation_coeff {ι σ K : Type*} [Finite ι] [CommSemiring K] (d D : ℕ)
    (Y : ι → MvPolynomial σ K) (v : BoundedMonomial ι D → K) (a : BoundedMonomial σ (d * D)) :
    (aeval Y (equation v)).coeff a.val = (relationMatrix Y d D *ᵥ v) a := by
  simp only [equation_aeval, coeff_sum, coeff_smul, smul_eq_mul, relationMatrix, Matrix.mulVec,
    dotProduct, mul_comm]

private theorem equation_aeval_degree {ι σ K : Type*} [Finite ι] [CommSemiring K] {d D : ℕ}
    (Y : ι → MvPolynomial σ K) (hY : ∀ i, (Y i).totalDegree ≤ d) (v : BoundedMonomial ι D → K) :
    (aeval Y (equation v)).totalDegree ≤ d * D := by
  rw [equation_aeval]
  apply totalDegree_finsetSum_le
  intro b _
  apply (totalDegree_smul_le _ _).trans
  calc
    _ ≤ ∑ i ∈ b.val.support, (Y i ^ b.val i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ b.val.support, b.val i * d := Finset.sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hY i))
    _ ≤ d * D := by
      rw [← Finset.sum_mul, Nat.mul_comm d D]
      exact Nat.mul_le_mul_right _ b.property

private theorem substitution_eq_zero_iff {ι σ K : Type*} [Finite ι] [CommSemiring K] {d D : ℕ}
    (Y : ι → MvPolynomial σ K) (hY : ∀ i, (Y i).totalDegree ≤ d) (v : BoundedMonomial ι D → K) :
    aeval Y (equation v) = 0 ↔ relationMatrix Y d D *ᵥ v = 0 := by
  constructor
  · intro he
    funext a
    rw [← equation_coeff, he]
    rfl
  · intro hm
    apply MvPolynomial.ext
    intro a
    by_cases h : a ∈ (aeval Y (equation v)).support
    · have ha := (le_totalDegree h).trans (equation_aeval_degree Y hY v)
      exact (equation_coeff d D Y v ⟨a, ha⟩).trans (congrFun hm ⟨a, ha⟩)
    · exact notMem_support_iff.mp h

private theorem equation_of_coeff {ι K : Type*} [Finite ι] [CommSemiring K] {D : ℕ}
    (q : MvPolynomial ι K) (hq : q.totalDegree ≤ D) :
    equation (fun b : BoundedMonomial ι D => q.coeff b.val) = q := by
  classical
  apply MvPolynomial.ext
  intro a
  rw [equation, coeff_sum]
  by_cases h : a.degree ≤ D
  · let b : BoundedMonomial ι D := ⟨a, h⟩
    have he (i : BoundedMonomial ι D) : i.val = a ↔ i = b :=
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp only [coeff_monomial, he, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  · have he (i : BoundedMonomial ι D) : i.val ≠ a := fun hi => h (hi ▸ i.property)
    simp only [coeff_monomial, he, ite_false, Finset.sum_const_zero]
    exact (notMem_support_iff.mp (fun ha => h ((le_totalDegree ha).trans hq))).symm

private theorem eval_substitute {ι σ K : Type*} [CommSemiring K]
    (Y : ι → MvPolynomial σ K) (q : MvPolynomial ι K) (x : σ → K) :
    eval x (aeval Y q) = eval (fun i => eval x (Y i)) q := by
  change eval x (eval₂ C Y q) = _
  rw [eval_eval₂]
  have he : (eval x).comp C = RingHom.id K := by ext; simp
  rw [he, eval₂_id]

/-- Over an infinite field, equations on the image are exactly the kernel of
formal polynomial substitution. -/
theorem vanishes_on_polynomialImage_iff {ι σ K : Type*} [Field K] [Infinite K]
    (Y : ι → MvPolynomial σ K) (q : MvPolynomial ι K) :
    (∀ y ∈ polynomialImage Y, eval y q = 0) ↔ aeval Y q = 0 := by
  constructor
  · intro hv
    apply MvPolynomial.funext
    intro x
    rw [eval_substitute, hv _ ⟨x, rfl⟩, map_zero]
  · rintro hv _ ⟨x, rfl⟩
    rw [← eval_substitute, hv, map_zero]

/-- Relabeling the parameters of a polynomial map leaves its image fixed. -/
theorem polynomialImage_rename {ι σ τ K : Type*} [CommSemiring K]
    (e : σ ≃ τ) (Y : ι → MvPolynomial σ K) :
    polynomialImage (fun i => rename e (Y i)) = polynomialImage Y := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x ∘ e, funext fun i => (eval_rename e x (Y i)).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨x ∘ e.symm, funext fun i => ?_⟩
    change eval (x ∘ e.symm) (rename e (Y i)) = eval x (Y i)
    rw [eval_rename, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

/-- An actual affine image-closure point satisfies the row criterion at every degree cutoff. -/
theorem rowExpression_of_mem_imageClosure {ι σ K : Type*} [Finite ι] [Finite σ] [Field K]
    {d : ℕ} (D : ℕ) (Y : ι → MvPolynomial σ K) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (c : ι → K) (hc : c ∈ imageClosure (polynomialImage Y)) :
    ∃ w, w ᵥ* relationMatrix Y d D = pointRow c D := by
  apply (rowExpression_iff _ _).2
  intro v hv
  rw [← equation_eval]
  apply hc
  rintro _ ⟨x, rfl⟩
  rw [← eval_substitute, (substitution_eq_zero_iff Y hY v).2 hv, map_zero]

/-- Over an infinite field every bounded-degree equation vanishing on the polynomial
image vanishes at a point whose monomial values have a row expression. -/
theorem vanishes_of_rowExpression {ι σ K : Type*} [Finite ι] [Finite σ] [Field K] [Infinite K]
    {d D : ℕ} (Y : ι → MvPolynomial σ K) (c : ι → K)
    (hr : ∃ w, w ᵥ* relationMatrix Y d D = pointRow c D)
    (q : MvPolynomial ι K) (hq : q.totalDegree ≤ D)
    (hvan : ∀ y ∈ polynomialImage Y, eval y q = 0) : eval c q = 0 := by
  let v (b : BoundedMonomial ι D) := q.coeff b.val
  have he : equation v = q := equation_of_coeff q hq
  have hzero := (vanishes_on_polynomialImage_iff Y q).1 hvan
  rw [← he, equation_eval]
  apply (rowExpression_iff _ _).1 hr
  funext a
  rw [← equation_coeff, he, hzero]
  rfl

/-- The row expression can be chosen in the field of definition even when the
image-closure hypothesis is given over its algebraic closure or another field extension. -/
theorem rowExpression_of_mem_imageClosure_extension {ι σ K E : Type*}
    [Finite ι] [Finite σ] [Field K] [Field E] (f : K →+* E) {d : ℕ} (D : ℕ)
    (Y : ι → MvPolynomial σ K) (hY : ∀ i, (Y i).totalDegree ≤ d) (c : ι → K)
    (hc : f ∘ c ∈ imageClosure (polynomialImage (fun i => map f (Y i)))) :
    ∃ w, w ᵥ* relationMatrix Y d D = pointRow c D := by
  have hg (i : ι) : (map f (Y i)).totalDegree ≤ d :=
    (Finset.sup_mono (support_map_subset f (Y i))).trans (hY i)
  have he := rowExpression_of_mem_imageClosure D _ hg _ hc
  rw [relationMatrix_map, pointRow_map] at he
  apply (rowExpression_iff _ _).2
  intro v hv
  have hm : (relationMatrix Y d D).map f *ᵥ (f ∘ v) = 0 := by
    funext a
    rw [← f.map_mulVec, hv]
    exact f.map_zero
  apply f.injective
  rw [f.map_dotProduct, f.map_zero]
  exact (rowExpression_iff _ _).1 he _ hm

end BranchSpecialization

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchSpecializationHeight
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace BranchSpecialization

open MvPolynomial

variable {σ ι : Type*}

/-- Compatibility with the integer coefficient sum in the universal parse table. -/
theorem intCast_coefficientNorm (p : MvPolynomial σ ℤ) :
    (coefficientNorm p : ℤ) = ∑ a ∈ p.support, |p.coeff a| := by
  simp [coefficientNorm]

private theorem partial_norm_le (s : Finset (σ →₀ ℕ)) (p : MvPolynomial σ ℤ) :
    ∑ a ∈ s, (p.coeff a).natAbs ≤ coefficientNorm p := by
  classical
  calc
    _ = ∑ a ∈ s ∩ p.support, (p.coeff a).natAbs := by
      symm
      apply Finset.sum_subset (Finset.inter_subset_left)
      intro a ha hn
      have h : a ∉ p.support := fun hs => hn (Finset.mem_inter.mpr ⟨ha, hs⟩)
      simp [notMem_support_iff.mp h]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.inter_subset_right)

/-- Each coefficient is bounded by the coefficient norm, including exponents
outside the support. -/
theorem natAbs_coeff_le_norm (p : MvPolynomial σ ℤ) (a : σ →₀ ℕ) :
    (p.coeff a).natAbs ≤ coefficientNorm p := by
  classical
  simpa only [Finset.sum_singleton] using partial_norm_le {a} p

private theorem norm_sum_le {α : Type*} (s : Finset α) (f : α → MvPolynomial σ ℤ) :
    coefficientNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coefficientNorm (f i) := by
  let t := (∑ i ∈ s, f i).support
  calc
    coefficientNorm (∑ i ∈ s, f i) = ∑ a ∈ t, (∑ i ∈ s, (f i).coeff a).natAbs := by
      simp only [coefficientNorm, t, coeff_sum]
    _ ≤ ∑ a ∈ t, ∑ i ∈ s, ((f i).coeff a).natAbs :=
      Finset.sum_le_sum fun _ _ => Int.natAbs_sum_le _ _
    _ = ∑ i ∈ s, ∑ a ∈ t, ((f i).coeff a).natAbs := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun _ _ => partial_norm_le _ _

private theorem norm_monomial (a : σ →₀ ℕ) (z : ℤ) :
    coefficientNorm (monomial a z) = z.natAbs := by
  classical
  by_cases h : z = 0 <;> simp [coefficientNorm, support_monomial, coeff_monomial, h]

/-- Submultiplicativity of the integral coefficient norm. Each pair of source
monomials contributes at most its product of absolute coefficients. -/
theorem coefficientNorm_mul_le (p q : MvPolynomial σ ℤ) :
    coefficientNorm (p * q) ≤ coefficientNorm p * coefficientNorm q := by
  classical
  have hex : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
      monomial (a + b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    simp only [Finset.sum_mul, Finset.mul_sum, monomial_mul]
    exact Finset.sum_comm
  rw [hex]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support,
        coefficientNorm (monomial (a + b) (p.coeff a * q.coeff b)) :=
      Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ = _ := by
      simp only [norm_monomial, Int.natAbs_mul]
      simp only [coefficientNorm, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

private theorem norm_one : coefficientNorm (1 : MvPolynomial σ ℤ) = 1 :=
  norm_monomial (0 : σ →₀ ℕ) 1

private theorem norm_pow_le (p : MvPolynomial σ ℤ) (e : ℕ) :
    coefficientNorm (p ^ e) ≤ coefficientNorm p ^ e := by
  induction e with
  | zero => simp [norm_one]
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (coefficientNorm_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

private theorem norm_prod_le {α : Type*} (s : Finset α) (f : α → MvPolynomial σ ℤ) :
    coefficientNorm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coefficientNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [norm_one]
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (coefficientNorm_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

/-- An entry of the substitution matrix needs at most the degree bound times
the number of bits bounding the coefficient norm of a coordinate. -/
theorem relationMatrix_entry_bound (Y : ι → MvPolynomial σ ℤ) (d D b : ℕ)
    (hY : ∀ i, coefficientNorm (Y i) ≤ 2 ^ b)
    (a : BoundedMonomial σ (d * D)) (u : BoundedMonomial ι D) :
    ((relationMatrix Y d D) a u).natAbs ≤ 2 ^ (b * D) := by
  calc
    _ ≤ _ := natAbs_coeff_le_norm _ _
    _ ≤ _ := norm_prod_le u.val.support _
    _ ≤ ∏ i ∈ u.val.support, (2 ^ b) ^ u.val i :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ =>
        (norm_pow_le _ _).trans (Nat.pow_le_pow_left (hY i) _)
    _ = 2 ^ (b * u.val.degree) := by
      rw [pow_mul, Finsupp.degree_apply, Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left b u.property)

/-- The row index injects into the box of exponents in `0,…,D`. -/
theorem card_boundedMonomial_le (σ : Type*) [Fintype σ] (D : ℕ) :
    Fintype.card (BoundedMonomial σ D) ≤ (D + 1) ^ Fintype.card σ := by
  classical
  let f (a : BoundedMonomial σ D) (i : σ) : Fin (D + 1) :=
    ⟨a.val i, Nat.lt_succ_of_le ((Finsupp.le_degree i a.val).trans a.property)⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun hab i)
  simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- A single-exponential bound for the number of rows, with an explicit binary
exponent. The target coordinate count does not enter this estimate. -/
theorem relationMatrix_row_bound (σ : Type*) [Fintype σ] (d D : ℕ) :
    Fintype.card (BoundedMonomial σ (d * D)) ≤
      2 ^ (Nat.clog 2 (d * D + 1) * Fintype.card σ) := by
  rw [pow_mul]
  exact (card_boundedMonomial_le _ _).trans
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

end BranchSpecialization

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurvePlace
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- A point satisfying all relations on a subring of a field has a valuation
ring in that field taking its vanishing ideal into the maximal ideal. -/
theorem valuationRing_of_kernel_le {R K L : Type*} [CommRing R] [Field K] [Field L]
    (f : R →+* L) (g : R →+* K) (h : RingHom.ker f ≤ RingHom.ker g) :
    ∃ V : ValuationSubring L, f.range ≤ V.toSubring ∧
      ∀ r : R, g r = 0 → f r ∈ V.nonunits := by
  let specialization : f.range →+* K :=
    (Ideal.Quotient.lift (RingHom.ker f) g (fun r hr => h hr)).comp
      f.quotientKerEquivRange.symm.toRingHom
  have apply_specialization (r : R) : specialization (f.rangeRestrict r) = g r := by
    change (Ideal.Quotient.lift (RingHom.ker f) g (fun _ hr => h hr))
      (f.quotientKerEquivRange.symm (f.rangeRestrict r)) = g r
    have he : f.quotientKerEquivRange (Ideal.Quotient.mk (RingHom.ker f) r) = f.rangeRestrict r :=
      rfl
    rw [← he, RingEquiv.symm_apply_apply]
    rfl
  obtain ⟨V, hV, hm⟩ := Ideal.image_subset_nonunits_valuationSubring
    (RingHom.ker specialization) (RingHom.ker_ne_top specialization)
  refine ⟨V, hV, fun r hr => hm ⟨f.rangeRestrict r, ?_, rfl⟩⟩
  exact (apply_specialization r).trans hr

private theorem eval_table {σ ι K : Type*} [Field K] (Y : ι → MvPolynomial σ K)
    (a : σ → K) (q : MvPolynomial ι K) :
    eval a (eval₂Hom C Y q) = eval (fun i => eval a (Y i)) q := by
  change eval a (eval₂ C Y q) = _
  rw [eval_eval₂]
  have h : (eval a).comp C = RingHom.id K := by ext; simp
  rw [h, eval₂_id]

/-- The valuative characterization of polynomial image closure. All polynomials
in the outputs are regular at the same place, with the residue given by their
evaluation at the prescribed coefficient vector. -/
theorem mem_imageClosure_iff_valuation {σ ι K : Type*} [Field K] [Infinite K]
    (Y : ι → MvPolynomial σ K) (c : ι → K) :
    c ∈ imageClosure (Set.range (fun a : σ → K => fun i => eval a (Y i))) ↔
      ∃ V : ValuationSubring (ParameterField σ K), (genericTable Y).range ≤ V.toSubring ∧
        ∀ q : MvPolynomial ι K,
          genericTable Y q - genericTable Y (C (eval c q)) ∈ V.nonunits := by
  let inc := algebraMap (MvPolynomial σ K) (ParameterField σ K)
  have hi : Function.Injective inc := IsFractionRing.injective _ _
  constructor
  · intro hc
    have hker : RingHom.ker (genericTable Y) ≤ RingHom.ker (eval c) := by
      intro q hq
      change eval c q = 0
      apply hc q
      rintro _ ⟨a, rfl⟩
      rw [← eval_table]
      change inc (eval₂Hom C Y q) = 0 at hq
      have h : eval₂Hom C Y q = 0 := hi (hq.trans (map_zero inc).symm)
      rw [h, map_zero]
    obtain ⟨V, hV, hres⟩ := valuationRing_of_kernel_le (genericTable Y) (eval c) hker
    refine ⟨V, hV, fun q => ?_⟩
    rw [← map_sub]
    exact hres (q - C (eval c q)) (by simp)
  · rintro ⟨V, _, hres⟩ q hq
    have hz : eval₂Hom C Y q = 0 := MvPolynomial.funext fun a => by
      rw [map_zero, eval_table]
      exact hq _ ⟨a, rfl⟩
    by_contra h
    let u := C (eval c q)⁻¹ * q
    have hu : eval c u = 1 := by simp [u, h]
    have hgu : genericTable Y u = 0 := by
      change inc (eval₂Hom C Y (C (eval c q)⁻¹ * q)) = 0
      rw [map_mul, hz, mul_zero, map_zero]
    have hm := hres u
    rw [hu, map_one, hgu, zero_sub] at hm
    have h1 : (1 : ParameterField σ K) ∈ V.nonunits := by simpa using V.nonunits.neg_mem hm
    simp [ValuationSubring.mem_nonunits_iff] at h1

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchGraph
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- A valuation chooses a standard projective chart in which all parameters are regular. -/
theorem exists_chart_in_valuation {σ L : Type*} [Finite σ] [Field L] (V : ValuationSubring L)
    (u : Option σ → L) (hu : u none = 1) :
    ∃ k, u k ≠ 0 ∧ ∀ j, u j / u k ∈ V := by
  classical
  let := Fintype.ofFinite σ
  obtain ⟨k, _, hk⟩ := Finset.univ.exists_max_image (V.valuation ∘ u) Finset.univ_nonempty
  have h : 1 ≤ V.valuation (u k) := by simpa [hu] using hk none (Finset.mem_univ _)
  have hp : 0 < V.valuation (u k) := zero_lt_one.trans_le h
  refine ⟨k, fun hz => ?_, fun j => ?_⟩
  · simp [hz] at hp
  · rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ hp]
    exact hk j (Finset.mem_univ _)

/-- Above a boundary output there is a point on the closed graph in some standard
projective chart. The point solves every relation on that chart, has its chosen
chart coordinate equal to one, and has precisely the prescribed output coordinates. -/
theorem exists_graphChart_point {σ ι K : Type*} [Field K] [IsAlgClosed K] [Finite σ] [Finite ι]
    (Y : ι → MvPolynomial σ K) (c : ι → K)
    (hc : c ∈ imageClosure (Set.range (fun a : σ → K => fun i => eval a (Y i)))) :
    ∃ (k : Option σ) (z : Option σ → K), homogeneousParameters σ K k ≠ 0 ∧ z k = 1 ∧
      Sum.elim z c ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) := by
  classical
  obtain ⟨V, hV, hm⟩ := (mem_imageClosure_iff_valuation Y c).mp hc
  let u := homogeneousParameters σ K
  obtain ⟨k, hk, hu⟩ := exists_chart_in_valuation V u rfl
  let f := genericTable Y
  let scalar : K →+* V := (f.comp C).codRestrict V.toSubring fun a => hV ⟨C a, rfl⟩
  let zy : Option σ ⊕ ι → V :=
    Sum.elim (fun j => ⟨u j / u k, hu j⟩) (fun i => ⟨f (X i), hV ⟨X i, rfl⟩⟩)
  let lift := eval₂Hom scalar zy
  have hh : V.subtype.comp lift = graphChartMap Y k := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, lift, graphChartMap, eval₂Hom_C]
      rfl
    · intro a
      simp only [RingHom.comp_apply, lift, graphChartMap, eval₂Hom_X']
      cases a <;> rfl
  let res := (IsLocalRing.residue V).comp lift
  obtain ⟨M, hM, hRM⟩ := (RingHom.ker res).exists_le_maximal (RingHom.ker_ne_top res)
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hM
  have hex (P : MvPolynomial (Option σ ⊕ ι) K) (hP : res P = 0) : aeval x P = 0 := by
    apply (mem_vanishingIdeal_singleton_iff x P).mp
    rw [← hx]
    exact hRM hP
  have kernel (P : MvPolynomial (Option σ ⊕ ι) K) (hP : graphChartMap Y k P = 0) :
      res P = 0 := by
    have hz : lift P = 0 := Subtype.ext (by change (V.subtype.comp lift) P = 0; rwa [hh])
    simp [res, hz]
  have hfirst : x (.inl k) = 1 := by
    have h := hex (X (.inl k) - 1) (kernel _ (by
      rw [map_sub, map_one]; unfold graphChartMap; rw [eval₂Hom_X'];
      exact sub_eq_zero.mpr (div_self hk)))
    simpa [sub_eq_zero] using h
  have hy (i : ι) : x (.inr i) = c i := by
    have h := hex (X (.inr i) - C (c i)) (by
      change IsLocalRing.residue V (lift _) = 0
      rw [IsLocalRing.residue_eq_zero_iff]
      apply V.coe_mem_nonunits_iff.mp
      change V.subtype.comp lift _ ∈ V.nonunits
      rw [hh]
      rw [map_sub]; unfold graphChartMap; rw [eval₂Hom_X', eval₂Hom_C]
      simpa only [eval_X, Sum.elim_inr, RingHom.comp_apply] using hm (X i))
    simpa [sub_eq_zero] using h
  refine ⟨k, x ∘ Sum.inl, hk, hfirst, ?_⟩
  have hxzc : Sum.elim (x ∘ Sum.inl) c = x := by
    funext j
    cases j with
    | inl i => rfl
    | inr i => exact (hy i).symm
  rw [hxzc]
  exact fun P hP => hex P (kernel P hP)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ModelExtension
section

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

variable {ι K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Taking a linear functional of a polynomial value at ground-field coordinates
is the same as applying the functional to each coefficient before evaluation. -/
private theorem eval_coefficientFunctional (f : E →ₗ[K] K) (p : MvPolynomial ι E)
    (y : ι → K) :
    eval y (∑ d ∈ p.support, monomial d (f (p.coeff d))) =
      f (eval (algebraMap K E ∘ y) p) := by
  classical
  rw [eval_eq (algebraMap K E ∘ y) p]
  simp only [map_sum, eval_monomial, Finsupp.prod, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro d _
  let a := ∏ i ∈ d.support, y i ^ d i
  have ha : algebraMap K E a = ∏ i ∈ d.support, (algebraMap K E (y i)) ^ d i := by
    simp [a]
  rw [← ha, mul_comm (p.coeff d), ← Algebra.smul_def, f.map_smul, smul_eq_mul, mul_comm]

/-- A ground-field point in the polynomial-vanishing closure of a set stays
in the closure after scalar extension. -/
theorem map_mem_imageClosure {S : Set (ι → K)} {T : Set (ι → E)} {x : ι → K}
    (hST : ∀ y ∈ S, algebraMap K E ∘ y ∈ T) (hx : x ∈ imageClosure S) :
    algebraMap K E ∘ x ∈ imageClosure T := by
  intro p hp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro f
  rw [← eval_coefficientFunctional]
  apply hx
  intro y hy
  rw [eval_coefficientFunctional, hp _ (hST y hy), map_zero]

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ModelBaseChange
section

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

variable {K E σ : Type*} [Field K] [Field E] [Algebra K E]

private theorem specialization {k e a σ : Type*} [Field k] [Field a] {d m : ℕ}
    (g : VPVNP.Circuit (MvPolynomial e k) σ m) (t : MvPolynomial (DegreeMonomial σ d) k)
    (f : MvPolynomial e k →+* a) :
    eval₂ (f.comp C) (coeffVector d (g.mapConstants f).polynomial) t =
      f (eval₂ C (fun j : DegreeMonomial σ d => g.polynomial.coeff j.val) t) := by
  rw [hom_eval₂, VPVNP.Circuit.map_polynomial]
  congr 1

/-- An equation holding on the degree component of every size-bounded circuit over an
infinite base field holds over an arbitrary extension field, at the same gate count. -/
theorem circuitImage_equation_baseChange [Infinite K] {d s : ℕ}
    (t : MvPolynomial (DegreeMonomial σ d) K)
    (ht : ∀ x ∈ circuitImage K σ d s, eval x t = 0) :
    ∀ x ∈ circuitImage E σ d s, eval x (map (algebraMap K E) t) = 0 := by
  rintro _ ⟨m, hm, c, rfl⟩
  let g := c.mapConstants (X : E → MvPolynomial E K)
  let u := eval₂ C (fun j : DegreeMonomial σ d => g.polynomial.coeff j.val) t
  have hu : u = 0 := by
    apply MvPolynomial.funext
    intro a
    rw [map_zero, ← specialization g t (eval a)]
    have ha : (eval a).comp C = RingHom.id K := by ext x; simp
    simpa only [ha, eval₂_id] using ht _ ⟨m, hm, g.mapConstants (eval a), rfl⟩
  let f := (aeval (id : E → E) : MvPolynomial E K →ₐ[K] E).toRingHom
  have hc : g.mapConstants f = c := by
    rw [VPVNP.Circuit.mapConstants_comp]
    apply VPVNP.Circuit.mapConstants_self
    intro x _
    simp [f]
  have hf : f.comp C = algebraMap K E := by ext a; simp [f]
  rw [eval_map, ← hf, ← hc, specialization]
  change f u = 0
  rw [hu, map_zero]

/-- Degree-component border membership over an infinite field descends from the extended
circuit image. This direction extends the equations by specializing generic scalar inputs. -/
theorem geometricApprox_of_baseChange [Infinite K] {d s : ℕ} {p : MvPolynomial σ K}
    (h : geometricApprox d s (map (algebraMap K E) p)) : geometricApprox d s p := by
  intro t ht
  have he := h (map (algebraMap K E) t) (circuitImage_equation_baseChange t ht)
  rw [coeffVector_map, ← map_eval] at he
  exact (algebraMap K E).injective (he.trans (map_zero _).symm)

/-- Ground points have the same degree-component image-closure membership over any extension
of an infinite field. Both the equations and the circuit scalar labels may be extended. -/
theorem geometricApprox_map_iff [Infinite K] (d s : ℕ) (p : MvPolynomial σ K) :
    geometricApprox d s (map (algebraMap K E) p) ↔ geometricApprox d s p := by
  refine ⟨geometricApprox_of_baseChange, fun h => ?_⟩
  unfold geometricApprox
  rw [coeffVector_map]
  apply map_mem_imageClosure _ h
  rintro _ ⟨m, hm, c, rfl⟩
  exact ⟨m, hm, c.mapConstants (algebraMap K E), by rw [c.map_polynomial, coeffVector_map]⟩

/-- For any base field, comparing geometric approximations passes to an embedding of its
algebraic closure into an algebraic closure of the extension. -/
theorem borderApprox_map_iff (d s : ℕ) (p : MvPolynomial σ K) :
    BorderApprox d s (map (algebraMap K E) p) ↔ BorderApprox d s p := by
  let : Algebra K (AlgebraicClosure E) :=
    ((algebraMap E (AlgebraicClosure E)).comp (algebraMap K E)).toAlgebra
  let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure E := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure E) := i.toRingHom.toAlgebra
  have hcomp : (algebraMap (AlgebraicClosure K) (AlgebraicClosure E)).comp
      (algebraMap K (AlgebraicClosure K)) =
      (algebraMap E (AlgebraicClosure E)).comp (algebraMap K E) := by
    ext x
    exact i.commutes x
  simpa only [BorderApprox, map_map, hcomp] using
    (geometricApprox_map_iff (E := AlgebraicClosure E) d s (map (algebraMap K (AlgebraicClosure K)) p))

/-- The geometric border size of a polynomial is invariant under extension of the scalar
field. -/
theorem borderSize_map (d : ℕ) (p : MvPolynomial σ K) :
    borderSize d (map (algebraMap K E) p) = borderSize d p := by
  apply Nat.le_antisymm
  · exact borderSize_le_iff.mpr ((borderApprox_map_iff _ _ _).mpr (borderSize_spec _ _))
  · exact borderSize_le_iff.mpr ((borderApprox_map_iff _ _ _).mp (borderSize_spec _ _))

/-- The geometric border size of an integer polynomial depends on the characteristic
alone. In positive characteristic it is the value over the prime field, and in characteristic
zero it is the value over the rationals. -/
theorem borderSize_intCast_eq {K F σ : Type*} [Field K] [Field F] (q d : ℕ)
    [CharP K q] [CharP F q] (p : MvPolynomial σ ℤ) :
    borderSize d (map (Int.castRingHom K) p) = borderSize d (map (Int.castRingHom F) p) := by
  have through (k : Type) [Field k] [Algebra k K] [Algebra k F] :
      borderSize d (map (Int.castRingHom K) p) = borderSize d (map (Int.castRingHom F) p) := by
    have hK : (algebraMap k K).comp (Int.castRingHom k) = Int.castRingHom K := Subsingleton.elim ..
    have hF : (algebraMap k F).comp (Int.castRingHom k) = Int.castRingHom F := Subsingleton.elim ..
    simpa only [map_map, hK, hF] using (borderSize_map (E := K) d (map (Int.castRingHom k) p)).trans
      (borderSize_map (E := F) d (map (Int.castRingHom k) p)).symm
  rcases CharP.char_is_prime_or_zero K q with hp | rfl
  · let : Fact q.Prime := ⟨hp⟩
    let := ZMod.algebra K q
    let := ZMod.algebra F q
    exact through (ZMod q)
  · let := CharP.charP_to_charZero K
    let := CharP.charP_to_charZero F
    exact through ℚ

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveDVR
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

/-- A valuation subring centered at a nonzero prime of a Dedekind subring with
the same fraction field is the local ring at its center. -/
theorem valuation_eq_localization {L : Type*} [Field L] (B : Subring L)
    [IsDedekindDomain B] [IsFractionRing B L]
    (V : ValuationSubring L) (hBV : B ≤ V.toSubring)
    (hne : (IsLocalRing.maximalIdeal V).comap (Subring.inclusion hBV) ≠ ⊥) :
    (LocalSubring.ofPrime B ((IsLocalRing.maximalIdeal V).comap
      (Subring.inclusion hBV))).toSubring = V.toSubring := by
  let i := Subring.inclusion hBV
  let P := (IsLocalRing.maximalIdeal V).comap i
  let W := (LocalSubring.ofPrime B P).toSubring
  have : IsDiscreteValuationRing W :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hne W
  have : IsFractionRing W L :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl W L
  have hu (a : P.primeCompl) : IsUnit (i a.val) := by
    by_contra h
    exact a.property h
  let f : W →+* V := IsLocalization.lift (S := W) hu
  have hf (x : B) : f (algebraMap B W x) = i x := IsLocalization.lift_eq hu x
  have incl : V.subtype.comp f = W.subtype := by
    apply IsLocalization.ringHom_ext P.primeCompl
    ext x
    change (f (algebraMap B W x) : L) = x.val
    rw [hf]
    rfl
  have : IsLocalHom f := by
    constructor
    intro w hw
    obtain ⟨x, y, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl w
    apply (IsLocalization.AtPrime.isUnit_mk'_iff W P x y).mpr
    have hmul : f (IsLocalization.mk' W x y) * i y.val = i x := by
      rw [← hf, ← hf, ← map_mul, IsLocalization.mk'_spec]
    change ¬ ¬ IsUnit (i x)
    exact not_not.mpr (hmul ▸ hw.mul (hu y))
  have surj := (bijective_rangeRestrict_comp_of_valuationRing f V.subtype incl).surjective
  change W = V.toSubring
  apply le_antisymm
  · intro x hx
    have e : (f ⟨x, hx⟩ : L) = x := RingHom.congr_fun incl ⟨x, hx⟩
    rw [← e]
    exact (f ⟨x, hx⟩).property
  · intro x hx
    obtain ⟨y, hy⟩ := surj (V.subtype.rangeRestrict ⟨x, hx⟩)
    have e : y.val = x := (RingHom.congr_fun incl y).symm.trans (congrArg Subtype.val hy)
    exact e ▸ y.property

/-- A place above zero is the local ring at a nonzero prime of the normalization
of the parameter line. -/
theorem exists_normalized_center {K L : Type*} [Field K] [Field L]
    [Algebra (Polynomial K) L] [Algebra (FractionRing (Polynomial K)) L]
    [IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) L]
    [FiniteDimensional (FractionRing (Polynomial K)) L]
    [Algebra.IsSeparable (FractionRing (Polynomial K)) L]
    (V : ValuationSubring L) (hregular : ∀ a : Polynomial K, algebraMap _ L a ∈ V)
    (hzero : algebraMap (Polynomial K) L Polynomial.X ∈ V.nonunits) :
    ∃ (P : Ideal (lineNormalization K L)) (_ : P.IsPrime), P ≠ ⊥ ∧
      (LocalSubring.ofPrime (lineNormalization K L) P).toSubring = V.toSubring := by
  let B := (integralClosure (Polynomial K) L).toSubring
  have : IsDedekindDomain B := inferInstanceAs (IsDedekindDomain (integralClosure (Polynomial K) L))
  have : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension
    (Polynomial K) (FractionRing (Polynomial K)) L (integralClosure (Polynomial K) L)
  have : IsIntegrallyClosedIn V.toSubring L := inferInstanceAs (IsIntegrallyClosedIn V L)
  have hBV : B ≤ V.toSubring := Subring.integralClosure_le_iff.mpr hregular
  let P := (IsLocalRing.maximalIdeal V).comap (Subring.inclusion hBV)
  let t : B := ⟨algebraMap (Polynomial K) L Polynomial.X, isIntegral_algebraMap⟩
  have hne : P ≠ ⊥ := by
    have hm : t ∈ P := V.coe_mem_nonunits_iff.mp hzero
    have h : t ≠ 0 := by
      apply mt (congrArg Subtype.val)
      change algebraMap (Polynomial K) L Polynomial.X ≠ 0
      rw [IsScalarTower.algebraMap_apply (Polynomial K) (FractionRing (Polynomial K)) L]
      let j := algebraMap (FractionRing (Polynomial K)) L
      let k := algebraMap (Polynomial K) (FractionRing (Polynomial K))
      intro hz
      exact Polynomial.X_ne_zero ((IsFractionRing.injective _ _ : Function.Injective k)
        ((j.injective (hz.trans (map_zero j).symm)).trans (map_zero k).symm))
    exact fun e => h (show t ∈ (⊥ : Ideal B) from e ▸ hm)
  exact ⟨P, inferInstance, hne, valuation_eq_localization B V hBV hne⟩

/-- Above `t = 0` a valuation ring of a finite separable one-variable function
field is discrete. The regularity of any outputs in the ring is preserved. -/
theorem discrete_place_over_parameter {K L : Type*} [Field K] [Field L]
    [Algebra (Polynomial K) L] [Algebra (FractionRing (Polynomial K)) L]
    [IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) L]
    [FiniteDimensional (FractionRing (Polynomial K)) L]
    [Algebra.IsSeparable (FractionRing (Polynomial K)) L]
    (V : ValuationSubring L) (hregular : ∀ a : Polynomial K, algebraMap _ L a ∈ V)
    (hzero : algebraMap (Polynomial K) L Polynomial.X ∈ V.nonunits) :
    IsDiscreteValuationRing V := by
  obtain ⟨P, _, hne, eq⟩ := exists_normalized_center V hregular hzero
  change IsDiscreteValuationRing V.toSubring
  rw [← eq]
  have : IsDedekindDomain (lineNormalization K L) :=
    inferInstanceAs (IsDedekindDomain (integralClosure (Polynomial K) L))
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ hne _

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MacaulayReduction
section

namespace OAI
namespace Computability
namespace VPVNP

namespace CertificateReduction

open MvPolynomial RadicalCertificate

variable {t : ℕ} {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- Base change commutes with the entire bounded Macaulay matrix. -/
theorem macaulayMatrix_map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (F : ι → MvPolynomial (Fin t) R) (H D : ℕ) :
    macaulayMatrix (fun i => map φ (F i)) H D = (macaulayMatrix F H D).map φ := by
  ext ⟨i, a⟩ j
  change (monomial a.val 1 * map φ (F i)).coeff j.val = φ ((monomial a.val 1 * F i).coeff j.val)
  rw [← coeff_map, map_mul, map_monomial, φ.map_one]

private theorem coefficientRow_one_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (D : ℕ) : (fun j : BoundedMonomial t D =>
      φ ((coefficientRow D (1 : MvPolynomial (Fin t) R)) j)) =
      coefficientRow D (1 : MvPolynomial (Fin t) S) := by
  funext j
  change φ ((1 : MvPolynomial (Fin t) R).coeff j.val) = _
  rw [← coeff_map, map_one]
  rfl

private theorem totalDegree_map_le {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : MvPolynomial (Fin t) R) : (map φ f).totalDegree ≤ f.totalDegree :=
  Finset.sup_mono (support_map_subset φ f)

/-- A uniform weak certificate degree bound turns a failed Macaulay row test
over the base field into a common zero in the extension where the bound holds. -/
theorem commonZero_of_one_notMem {K E : Type*} [Field K] [Field E] [Algebra K E]
    (F : ι → MvPolynomial (Fin t) K) (H d : ℕ) (hdeg : ∀ i, (F i).totalDegree ≤ d)
    (hmem : coefficientRow (H + d) (1 : MvPolynomial (Fin t) K) ∉
      Submodule.span K (Set.range (macaulayMatrix F H (H + d)).row))
    (bound : WeakCertificateBound E ι t d H) : ∃ x : Fin t → E, ∀ i, aeval x (F i) = 0 := by
  by_contra hno
  let φ := algebraMap K E
  let G (i : ι) := map φ (F i)
  have hn : ¬ ∃ x : Fin t → E, ∀ i, eval x (G i) = 0 := by
    simpa only [G, eval_map, φ, aeval_def] using hno
  obtain ⟨A, hA, he⟩ := bound G (fun i => (totalDegree_map_le φ _).trans (hdeg i)) hn
  have hrow := coefficientRow_sum_mul_mem G A (H + d) hA
  rw [he, macaulayMatrix_map φ F, ← coefficientRow_one_map φ (H + d)] at hrow
  exact hmem (rowSpan_descent _ _ hrow)

end CertificateReduction

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SliceGeometryProjection
section

namespace OAI
namespace Computability
namespace VPVNP

namespace SliceGeometry

open MvPolynomial RadicalCertificate
open scoped Polynomial

variable {ι : Type*} {t : ℕ}

variable {E : Type*} [Field E]

/-- Specialization at `c` gives exactly the bounded coefficient matrix of the
original equations and the fiber equation `X_i - c`. -/
theorem coordinatePencil_eval (F : ι → MvPolynomial (Fin t) E) (i : Fin t)
    (H D : ℕ) (c : E) :
    (coordinatePencil F i H D).map (Polynomial.eval c) =
      macaulayMatrix (coordinateEquations F i c) H D := by
  let φ := Polynomial.evalRingHom c
  change (macaulayMatrix _ H D).map φ = _
  rw [← CertificateReduction.macaulayMatrix_map]
  congr 1
  funext j
  cases j with
  | none => simp [coordinateEquations, φ]
  | some j =>
    change map φ (map Polynomial.C (F j)) = F j
    rw [map_map, show φ.comp Polynomial.C = RingHom.id E from by ext; simp [φ], map_id]

/-- The indeterminate enters the coordinate fiber equation linearly. -/
theorem coordinatePencil_degree_le (F : ι → MvPolynomial (Fin t) E) (i : Fin t) (H D : ℕ)
    (r : Option ι × BoundedMonomial t H) (j : BoundedMonomial t D) :
    (coordinatePencil F i H D r j).natDegree ≤ 1 := by
  classical
  rw [coordinatePencil, macaulayMatrix_apply]
  split_ifs with h
  · rcases r with ⟨(_ | a), b⟩
    · change ((X i - C (Polynomial.X : E[X])).coeff _).natDegree ≤ 1
      rw [coeff_sub, coeff_X, coeff_C]
      apply (Polynomial.natDegree_sub_le ..).trans (max_le _ _)
      · split_ifs <;> simp
      · split_ifs <;> simp
    · change ((map Polynomial.C (F a)).coeff _).natDegree ≤ 1
      rw [coeff_map]
      simp
  · simp

theorem augmentedCoordinatePencil_degree_le (F : ι → MvPolynomial (Fin t) E) (i : Fin t)
    (H D : ℕ) (r : Option (Option ι × BoundedMonomial t H)) (j : BoundedMonomial t D) :
    (augmentedCoordinatePencil F i H D r j).natDegree ≤ 1 := by
  cases r with
  | none =>
    change (Polynomial.C _).natDegree ≤ 1
    simp
  | some r => exact coordinatePencil_degree_le F i H D r j

private theorem coordinateEquations_degree_le (F : ι → MvPolynomial (Fin t) E)
    {d : ℕ} (hF : ∀ a, (F a).totalDegree ≤ d) (hd : 1 ≤ d) (i : Fin t) (c : E)
    (a : Option ι) : (coordinateEquations F i c a).totalDegree ≤ d := by
  cases a with
  | some a => exact hF a
  | none =>
    apply (mem_restrictTotalDegree ..).mp
    apply Submodule.sub_mem
    · exact (mem_restrictTotalDegree ..).mpr (by simpa using hd)
    · exact (mem_restrictTotalDegree ..).mpr (by simp)

/-- The coordinate image is detected by failure of the bounded certificate
row test. The forward direction holds for any multiplier bound. -/
theorem coordinateImage_iff_row_notMem [Fintype ι] (F : ι → MvPolynomial (Fin t) E)
    (i : Fin t) (c : E) {H d : ℕ} (hF : ∀ a, (F a).totalDegree ≤ d) (hd : 1 ≤ d)
    (bound : WeakCertificateBound E (Option ι) t d H) :
    (∃ x : Fin t → E, (∀ a, eval x (F a) = 0) ∧ x i = c) ↔
      coefficientRow (H + d) (1 : MvPolynomial (Fin t) E) ∉ Submodule.span E
        (Set.range ((coordinatePencil F i H (H + d)).map (Polynomial.eval c)).row) := by
  rw [coordinatePencil_eval]
  let G := coordinateEquations F i c
  have hdeg := coordinateEquations_degree_le F hF hd i c
  constructor
  · rintro ⟨x, hx, hxi⟩ hmem
    have hz (a : Option ι) : aeval x (G a) = 0 := by
      cases a with
      | some a => simpa [G, coordinateEquations] using hx a
      | none => simp [G, coordinateEquations, hxi]
    have h := aeval_eq_zero_of_row_mem G hdeg 1 (by simp) hmem x hz
    simp at h
  · intro hmem
    obtain ⟨x, hx⟩ := CertificateReduction.commonZero_of_one_notMem G H d hdeg hmem bound
    exact ⟨x, fun a => by simpa [G, coordinateEquations] using hx (some a),
      by simpa [G, coordinateEquations, sub_eq_zero] using hx none⟩

/-- Appending the coefficient row of one turns the fiber test into a strict
inequality between the ranks of the two specialized matrix pencils. -/
theorem coordinateImage_iff_rank_lt [Fintype ι] (F : ι → MvPolynomial (Fin t) E)
    (i : Fin t) (c : E) {H d : ℕ} (hF : ∀ a, (F a).totalDegree ≤ d) (hd : 1 ≤ d)
    (bound : WeakCertificateBound E (Option ι) t d H) :
    (∃ x : Fin t → E, (∀ a, eval x (F a) = 0) ∧ x i = c) ↔
      ((coordinatePencil F i H (H + d)).map (Polynomial.eval c)).rank <
        ((augmentedCoordinatePencil F i H (H + d)).map (Polynomial.eval c)).rank := by
  let M := (coordinatePencil F i H (H + d)).map (Polynomial.eval c)
  let N := (augmentedCoordinatePencil F i H (H + d)).map (Polynomial.eval c)
  let v := coefficientRow (H + d) (1 : MvPolynomial (Fin t) E)
  have hrows : Set.range N.row = insert v (Set.range M.row) := by
    have hn : N.row none = v := by
      ext j
      exact Polynomial.eval_C
    ext w
    constructor
    · rintro ⟨(_ | r), rfl⟩
      · exact Or.inl hn
      · exact Or.inr ⟨r, rfl⟩
    · rintro (rfl | ⟨r, rfl⟩)
      · exact ⟨none, hn⟩
      · exact ⟨some r, rfl⟩
  rw [coordinateImage_iff_row_notMem F i c hF hd bound]
  change v ∉ Submodule.span E (Set.range M.row) ↔ M.rank < N.rank
  rw [M.rank_eq_finrank_span_row, N.rank_eq_finrank_span_row, hrows]
  constructor
  · intro hv
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (Submodule.span_mono (Set.subset_insert _ _)) (fun he => hv ?_)
    rw [he]
    exact Submodule.subset_span (Set.mem_insert _ _)
  · intro hlt hv
    rw [Submodule.span_insert_eq_span hv] at hlt
    exact hlt.false

variable {K : Type*} [Field K] [Algebra K E]

theorem geometricPinnedEquations_degree_le (F : ι → MvPolynomial (Fin t) K)
    (s : Finset (Fin t)) (a : Fin t → K) {d : ℕ}
    (hF : ∀ j, (F j).totalDegree ≤ d) (hd : 1 ≤ d) (j : ι ⊕ Fin t) :
    (geometricPinnedEquations (E := E) F s a j).totalDegree ≤ d := by
  refine (Finset.sup_mono (support_map_subset (algebraMap K E) (pinnedEquations F s a j))).trans ?_
  change (pinnedEquations F s a j).totalDegree ≤ d
  cases j with
  | inl j => exact hF j
  | inr j =>
    by_cases hj : j ∈ s
    · simpa only [pinnedEquations, Sum.elim_inr, ite_eq_left hj, coordinateEquations, Option.elim'_none] using
        coordinateEquations_degree_le F hF hd j (a j) none
    · simp [pinnedEquations, hj]

/-- The fixed-size pinned equation list cuts out precisely the partially pinned
geometric point set. -/
theorem mem_pinnedPoints_iff (F : ι → MvPolynomial (Fin t) K)
    (s : Finset (Fin t)) (a : Fin t → K) (x : Fin t → E) :
    x ∈ pinnedPoints {y : Fin t → E | ∀ j, aeval y (F j) = 0} s a ↔
      ∀ j, eval x (geometricPinnedEquations F s a j) = 0 := by
  have he (j : ι ⊕ Fin t) :
      eval x (geometricPinnedEquations F s a j) = aeval x (pinnedEquations F s a j) := by
    rw [geometricPinnedEquations, eval_map, aeval_def]
  simp_rw [he]
  constructor
  · rintro ⟨hF, hs⟩ (j | j)
    · exact hF j
    · by_cases hj : j ∈ s
      · simp [pinnedEquations, hj, hs j hj]
      · simp [pinnedEquations, hj]
  · intro h
    refine ⟨fun j => h (.inl j), fun j hj => ?_⟩
    simpa [pinnedEquations, hj, sub_eq_zero] using h (.inr j)

/-- Rank criterion for each coordinate of each partial pin, with the same
certificate bound and index types at every stage of the slicing procedure. -/
theorem mem_pinnedCoordinateImage_iff_rank_lt [Fintype ι] (F : ι → MvPolynomial (Fin t) K)
    (s : Finset (Fin t)) (a : Fin t → K) (i : Fin t) (c : E) {H d : ℕ}
    (hF : ∀ j, (F j).totalDegree ≤ d) (hd : 1 ≤ d)
    (bound : WeakCertificateBound E (Option (ι ⊕ Fin t)) t d H) :
    let G := geometricPinnedEquations (E := E) F s a
    c ∈ coordinateImage (pinnedPoints {y : Fin t → E | ∀ j, aeval y (F j) = 0} s a) i ↔
      ((coordinatePencil G i H (H + d)).map (Polynomial.eval c)).rank <
        ((augmentedCoordinatePencil G i H (H + d)).map (Polynomial.eval c)).rank := by
  dsimp only
  rw [← coordinateImage_iff_rank_lt _ i c (geometricPinnedEquations_degree_le F s a hF hd) hd bound]
  change (∃ x, x ∈ pinnedPoints _ s a ∧ x i = c) ↔ _
  simp_rw [mem_pinnedPoints_iff]

end SliceGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchBadLocus
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {m d : ℕ}

private theorem eval_split (g : Fin m → L) (δ : L) (W : MvPolynomial (Fin (m+1)) K) :
    Polynomial.eval₂ (aeval g).toRingHom δ (finSuccEquiv K m W) = aeval (Fin.cons δ g) W := by
  have he : (Polynomial.eval₂RingHom (aeval g).toRingHom δ).comp (finSuccEquiv K m).toRingHom =
      (aeval (Fin.cons δ g)).toRingHom := by
    apply ringHom_ext
    · intro k
      simp [finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [finSuccEquiv_X_zero]
      · simp [finSuccEquiv_X_succ]
  exact DFunLike.congr_fun he W

/-- From a relation in a nonzero graph function and a target map, extract a nonzero
equation cutting out the image of the zero locus of that function. The multiplier is a
polynomial in the graph function and target coordinates, so the identity specializes at
every graph point. -/
theorem bad_locus_of_relation (g : Fin m → L) (δ : L) (hδ : δ ≠ 0)
    (W : MvPolynomial (Fin (m+1)) K) (hW : W ≠ 0) (hz : aeval (Fin.cons δ g) W = 0) :
    ∃ f : MvPolynomial (Fin m) K, f ≠ 0 ∧ f.totalDegree ≤ W.totalDegree ∧
      ∃ q : MvPolynomial (Fin (m+1)) K, aeval g f = δ * aeval (Fin.cons δ g) q := by
  let split := finSuccEquiv K m
  let P := split W
  have hP : P ≠ 0 := (map_ne_zero_iff split split.injective).mpr hW
  obtain ⟨Q, he, hQ⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP 0
  simp only [map_zero, sub_zero] at he hQ
  have hf : Q.coeff 0 ≠ 0 := fun h => hQ (Polynomial.X_dvd_iff.mpr h)
  let ev := Polynomial.eval₂RingHom (aeval (R := K) g).toRingHom δ
  have hX : ev Polynomial.X = δ := Polynomial.eval₂_X _ _
  have hC (p) : ev (Polynomial.C p) = aeval g p := Polynomial.eval₂_C _ _
  have heval (V : MvPolynomial (Fin (m+1)) K) : ev (split V) = aeval (Fin.cons δ g) V :=
    eval_split g δ V
  have hzP : ev P = 0 := (heval W).trans hz
  have hzQ : ev Q = 0 := by
    rw [he, map_mul, map_pow, hX] at hzP
    exact (mul_eq_zero.mp hzP).resolve_left (pow_ne_zero _ hδ)
  have hdvd : split.symm Q ∣ W := by
    have hp : Q ∣ P := by rw [he]; exact dvd_mul_left Q _
    simpa [P] using map_dvd split.symm hp
  have hc : (split (split.symm Q)).coeff 0 ≠ 0 := by simpa using hf
  have hdeg := totalDegree_coeff_finSuccEquiv_add_le (split.symm Q) 0 hc
  change ((split (split.symm Q)).coeff 0).totalDegree + 0 ≤ _ at hdeg
  rw [split.apply_symm_apply, Nat.add_zero] at hdeg
  refine ⟨Q.coeff 0, hf, hdeg.trans (totalDegree_le_of_dvd_of_isDomain hdvd hW),
    split.symm (-Q.divX), ?_⟩
  have h := congrArg ev (Polynomial.X_mul_divX_add Q)
  rw [map_add, map_mul, hzQ, hX, hC] at h
  rw [← heval, split.apply_symm_apply, map_neg, mul_neg]
  exact eq_neg_of_add_eq_zero_right h

/-- A degree-bounded nonzero polynomial excludes all images of the exceptional set `δ = 0`
for an `m`-parameter rational map to `m` coordinates. -/
theorem rational_bad_locus [Infinite K] (x g : Fin m → L) (δ : L) (hδ : δ ≠ 0)
    (den : MvPolynomial (Fin m) K) (num : Fin (m+1) → MvPolynomial (Fin m) K)
    (hden : aeval x den ≠ 0) (hd : den.totalDegree ≤ d) (hn : ∀ i, (num i).totalDegree ≤ d)
    (hfrac : ∀ i, (Fin.cons δ g : Fin (m+1) → L) i * aeval x den = aeval x (num i)) :
    ∃ f : MvPolynomial (Fin m) K, f ≠ 0 ∧
      f.totalDegree ≤ perronSimplexBound (m+1) (d+1) ∧
      ∃ q : MvPolynomial (Fin (m+1)) K, aeval g f = δ * aeval (Fin.cons δ g) q := by
  obtain ⟨W, hW, hWd, hz⟩ := rational_perron_relation x (Fin.cons δ g) den num hden hd hn hfrac
  obtain ⟨f, hf, hfd, hq⟩ := bad_locus_of_relation g δ hδ W hW hz
  exact ⟨f, hf, hfd.trans hWd, hq⟩

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchRationalSubstitution
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {I σ K : Type*} [Field K]

/-- Uniform total-degree bound for a cleared chart numerator. -/
theorem clearedSubstitution_degree (den : MvPolynomial σ K) (num : I → MvPolynomial σ K)
    {d e : ℕ} (hd : den.totalDegree ≤ d) (hn : ∀ i, (num i).totalDegree ≤ d)
    (p : MvPolynomial I K) (hp : p.totalDegree ≤ e) :
    (clearedSubstitution den num e p).totalDegree ≤ e*d := by
  classical
  apply totalDegree_finsetSum_le
  intro a ha
  apply (totalDegree_mul ..).trans
  have hnum : (a.prod fun i j => num i ^ j).totalDegree ≤ a.degree * d := calc
    _ ≤ ∑ i ∈ a.support, (num i ^ a i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ a.support, a i * d := Finset.sum_le_sum fun i _ =>
      (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (hn i))
    _ = a.degree * d := (Finset.sum_mul ..).symm
  have hden := (totalDegree_pow den (e-a.degree)).trans (Nat.mul_le_mul_left _ hd)
  have hm := (totalDegree_mul (C (p.coeff a)) _).trans (by simpa using hnum)
  have he : a.degree ≤ e := (le_totalDegree ha).trans hp
  exact (Nat.add_le_add hm hden).trans_eq (by rw [← Nat.add_mul, Nat.add_sub_of_le he])

/-- The cleared numerator evaluates to the original expression multiplied by the
specified denominator power. This identity needs no division. -/
theorem eval_clearedSubstitution {L : Type*} [CommRing L] [Algebra K L]
    (x : σ → L) (g : I → L) (den : MvPolynomial σ K) (num : I → MvPolynomial σ K)
    (hg : ∀ i, g i * aeval x den = aeval x (num i)) {e : ℕ}
    (p : MvPolynomial I K) (hp : p.totalDegree ≤ e) :
    aeval x (clearedSubstitution den num e p) = aeval g p * (aeval x den)^e := by
  classical
  conv_rhs => lhs; rw [p.as_sum, map_sum]
  simp only [clearedSubstitution, map_sum, map_mul, map_pow, aeval_C, aeval_monomial, Finsupp.prod,
    map_prod, ← hg, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  change _ * (_ * (aeval x den)^a.degree) * (aeval x den)^(e-a.degree) = _ * _ * (aeval x den)^e
  have he : a.degree ≤ e := (le_totalDegree ha).trans hp
  rw [mul_assoc, mul_assoc, ← pow_add, Nat.add_sub_of_le he, mul_assoc]

/-- If a chart function vanishes, the corresponding target value lies on one nonzero
hypersurface of bounded degree. This holds on every point of the graph, since the identity
obtained over its generic parameter field belongs to the graph's defining kernel. -/
theorem rational_chart_bad_locus {L : Type*} [Infinite K] [Field L] [Algebra K L] {m d e : ℕ}
    (x : Fin m → L) (g : I → L) (den : MvPolynomial (Fin m) K) (num : I → MvPolynomial (Fin m) K)
    (hden : aeval x den ≠ 0) (hd : den.totalDegree ≤ d) (hn : ∀ i, (num i).totalDegree ≤ d)
    (hg : ∀ i, g i * aeval x den = aeval x (num i))
    (δ : MvPolynomial I K) (ψ : Fin m → MvPolynomial I K) (hδ : aeval g δ ≠ 0)
    (hδd : δ.totalDegree ≤ e) (hψd : ∀ i, (ψ i).totalDegree ≤ e) :
    ∃ f : MvPolynomial (Fin m) K, f ≠ 0 ∧ f.totalDegree ≤ perronSimplexBound (m+1) (e*d+1) ∧
      ∃ q : MvPolynomial I K, aeval g (aeval ψ f - δ*q) = 0 := by
  let v : Fin (m+1) → MvPolynomial I K := Fin.cons δ ψ
  let N := fun i => clearedSubstitution den num e (v i)
  have hv (i) : (v i).totalDegree ≤ e := Fin.cases hδd hψd i
  have hn' (i) : (N i).totalDegree ≤ e*d := clearedSubstitution_degree den num hd hn _ (hv i)
  have hnD : (den^e).totalDegree ≤ e*d := (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ hd)
  let p := fun i => aeval g (ψ i)
  have hfrac (i : Fin (m+1)) :
      (Fin.cons (aeval g δ) p : Fin (m+1) → L) i * aeval x (den^e) = aeval x (N i) := by
    rw [map_pow, eval_clearedSubstitution x g den num hg _ (hv i)]
    congr 1
    exact Fin.cases rfl (fun _ => rfl) i
  obtain ⟨f, hf, hfd, q, hq⟩ := rational_bad_locus x p (aeval g δ) hδ (den^e) N
    (by rw [map_pow]; exact pow_ne_zero _ hden) hnD hn' hfrac
  refine ⟨f, hf, hfd, aeval v q, ?_⟩
  rw [map_sub, map_mul, sub_eq_zero, ← AlgHom.comp_apply (aeval g) (aeval ψ),
    ← AlgHom.comp_apply (aeval g) (aeval v), comp_aeval, comp_aeval]
  have he : (fun i => aeval g (v i)) = Fin.cons (aeval g δ) p := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [he]
  exact hq

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchDegreeNormalization
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial Algebra VPVNP.RadicalCertificate

variable {K I : Type*} [Field K] [Infinite K] [Fintype I] {m D : ℕ}

private theorem normalized_relation
    (S : Subalgebra K (MvPolynomial (Fin m) K)) [Algebra.IsAlgebraic S (MvPolynomial (Fin m) K)]
    (v : I → S) (hv : adjoin K (Set.range v) = ⊤)
    (hd : ∀ i, (v i).val.totalDegree ≤ D) (T : S) (hT : T.val.totalDegree ≤ D) :
    ∃ (Q : Fin m → S) (U : MvPolynomial (Fin (m+1)) K),
      (∀ j, Q j ∈ Submodule.span K (Set.range v)) ∧
      U.totalDegree ≤ perronSimplexBound m D ∧ (finSuccEquiv K m U).Monic ∧
      aeval (Fin.cons T Q) U = 0 := by
  classical
  let v' := v ∘ (Fintype.equivFin I).symm
  have hr : Set.range v' = Set.range v := (Fintype.equivFin I).symm.surjective.range_comp v
  have hi (a : S) : IsIntegral (adjoin K (Set.range v')) a := by
    let z : adjoin K (Set.range v') := ⟨a, by rw [hr, hv]; trivial⟩
    exact isIntegral_algebraMap (x := z)
  obtain ⟨r, Q, hspan, hQ, hInt⟩ := VPVNP.LinearNormalization.exists_of_integral_adjoin v' hi
  have : Algebra.IsIntegral (adjoin K (Set.range Q)) S := ⟨hInt⟩
  have hb : IsTranscendenceBasis K Q :=
    (algebraicIndependent_iff_injective_aeval.mpr hQ).isTranscendenceBasis_iff_isAlgebraic.mpr
      ⟨fun x => (hInt x).isAlgebraic⟩
  have hdim := (hb.algebraMap_comp (A := MvPolynomial (Fin m) K)).cardinalMk_eq
    (IsTranscendenceBasis.mvPolynomial (Fin m) K)
  have : r = m := by simpa using hdim
  subst r
  rw [hr] at hspan
  have hdeg (j) : (Q j).val.totalDegree ≤ D := by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hspan j)
    rw [← ha]
    change (S.val (∑ i, a i • v i)).totalDegree ≤ D
    simp only [map_sum, map_smul]
    exact totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le ..).trans (hd i)
  let x : Fin (m+1) → S := Fin.cons T Q
  obtain ⟨W, hW, hWd, hWz⟩ := perron_relation (S.val ∘ x)
    (fun i => Fin.cases hT hdeg i)
  have hz : aeval x W = 0 := by
    apply Subtype.val_injective (p := (· ∈ S))
    change S.val ((aeval x) W) = 0
    rw [← AlgHom.comp_apply, comp_aeval]
    exact hWz
  have hiT : IsIntegral (aeval Q : MvPolynomial (Fin m) K →ₐ[K] S).range T := by
    rw [← adjoin_range_eq_range_aeval]
    exact hInt T
  obtain ⟨U, hmon, heq, _, hle⟩ := monic_relation_of_relation Q T hQ hiT W hW hz
  exact ⟨Q, U, hspan, hle.trans hWd, hmon, heq⟩

omit [Infinite K] in
private theorem map_relation {V A A' : Type*} [CommRing A] [CommRing A'] [Algebra K A]
    [Algebra K A'] (f : A →ₐ[K] A') (x : V → A) (q : MvPolynomial V K) (hq : aeval x q = 0) :
    aeval (f ∘ x) q = 0 := by
  change aeval (fun i => f (x i)) q = 0
  rw [← comp_aeval, AlgHom.comp_apply, hq, map_zero]

set_option maxHeartbeats 1000000 in
/-- An element of a polynomially parametrized algebra satisfies a monic relation in
linear combinations of its generators. The total degree is bounded in terms of parameter
count and generator degree, independently of the number of generators. -/
theorem monic_relation_in_span (g : I → MvPolynomial (Fin m) K)
    (T : MvPolynomial (Fin m) K) (hT : T ∈ adjoin K (Set.range g))
    (hTd : T.totalDegree ≤ D) (hd : ∀ i, (g i).totalDegree ≤ D) (hD : 1 ≤ D) :
    ∃ (Q : Fin m → MvPolynomial (Fin m) K) (U : MvPolynomial (Fin (m+1)) K),
      (∀ j, Q j ∈ Submodule.span K (Set.range g)) ∧
      U.totalDegree ≤ perronSimplexBound m D ∧ (finSuccEquiv K m U).Monic ∧
      aeval (Fin.cons T Q) U = 0 := by
  classical
  let A := MvPolynomial (Fin m) K
  let B := adjoin K (Set.range g)
  let allX : Set A := Set.range X
  have hxTop : adjoin B allX = ⊤ := by
    apply top_unique
    intro a _
    induction a using MvPolynomial.induction_on with
    | C k => exact (adjoin B allX).algebraMap_mem (algebraMap K B k)
    | add p q hp hq => exact (adjoin B allX).add_mem (hp trivial) (hq trivial)
    | mul_X p i hp => exact (adjoin B allX).mul_mem (hp trivial) (subset_adjoin ⟨i, rfl⟩)
  have : Algebra.IsAlgebraic (adjoin B allX) A := ⟨fun x => by
    let z : adjoin B allX := ⟨x, by rw [hxTop]; trivial⟩
    exact isAlgebraic_algebraMap (A := A) z⟩
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_subset (R := B) allX
  let j : s → A := Subtype.val
  let : Fintype s := ((Set.finite_range (X : Fin m → A)).subset hs).fintype
  let S' := adjoin B (Set.range j)
  let S := S'.restrictScalars K
  have : Algebra.IsAlgebraic S A := hb.isAlgebraic
  let lifted (i : I) : S := algebraMap B S' ⟨g i, subset_adjoin ⟨i, rfl⟩⟩
  let ind (a : s) : S := ⟨j a, subset_adjoin ⟨a, rfl⟩⟩
  let v : I ⊕ s → S := Sum.elim lifted ind
  have hr : Set.range (S.val ∘ v) = Set.range g ∪ Set.range j := by
    ext x
    constructor
    · rintro ⟨i | i, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr i, rfl⟩
  have hv : adjoin K (Set.range v) = ⊤ := by
    apply Subalgebra.map_injective (f := S.val) Subtype.val_injective
    rw [AlgHom.map_adjoin, ← Set.range_comp, hr, adjoin_union_eq_adjoin_adjoin, Algebra.map_top,
      Subalgebra.range_val]
  let t : S := algebraMap B S' ⟨T, hT⟩
  obtain ⟨Q, U, hQ, hUd, hmon, hz⟩ := normalized_relation S v hv
    (fun i => by
      cases i with
      | inl k => exact hd k
      | inr a =>
        obtain ⟨k, hk⟩ := hs a.property
        change (j a).totalDegree ≤ D
        rw [← show X k = j a from hk, totalDegree_X]
        exact hD) t hTd
  let retractB : S' →ₐ[B] B := (aeval (fun _ : s => (0 : B))).comp hb.1.repr
  let retract : S →ₐ[K] A := B.val.comp (retractB.restrictScalars K)
  have hfix (x : B) : retract (algebraMap B S' x) = (x : A) :=
    congrArg B.val (retractB.commutes x)
  have hkill (a : s) : retract (ind a) = 0 := by
    have ha : hb.1.repr (ind a) = X a := by
      apply hb.1
      exact (hb.1.aeval_repr (ind a)).trans (aeval_X (R := B) (Subtype.val : s → A) a).symm
    change B.val (aeval (fun _ : s => (0 : B)) (hb.1.repr (ind a))) = 0
    rw [ha, aeval_X, map_zero]
  refine ⟨retract ∘ Q, U, fun k => ?_, hUd, hmon, ?_⟩
  · obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hQ k)
    change retract (Q k) ∈ _
    rw [← ha, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    apply Submodule.smul_mem
    cases i with
    | inl k =>
      rw [show retract (v (.inl k)) = g k from hfix _]
      exact Submodule.subset_span ⟨k, rfl⟩
    | inr a => rw [show retract (v (.inr a)) = 0 from hkill a]; exact Submodule.zero_mem _
  · have he : retract ∘ Fin.cons t Q = Fin.cons T (retract ∘ Q) := by
      funext i
      exact Fin.cases (hfix _) (fun _ => rfl) i
    rw [← he]
    exact map_relation retract _ U hz

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchDegree
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

/-- A point distinguished from a polynomial image by any formal relation is distinguished
by a relation of singly exponential degree in the number of parameters. -/
theorem bounded_separating_relation {I K : Type*} [Field K] [Infinite K] [Fintype I]
    {h d : ℕ} (Y : I → MvPolynomial (Fin h) K) (c : I → K) (hd : ∀ i, (Y i).totalDegree ≤ d)
    (q : MvPolynomial I K) (hq : aeval Y q = 0) (hc : eval c q ≠ 0) :
    ∃ f : MvPolynomial I K, f.totalDegree ≤ 2 * perronSimplexBound (h+1) (d+1) ∧
      aeval Y f = 0 ∧ eval c f = 1 := by
  obtain ⟨Q, U, hQ, hU, hmon, hz⟩ := monic_relation_in_span (realizedDifferences Y c)
    (X 0) (parameter_mem_graph Y c q hq hc) (by simp) (realizedDifferences_degree Y hd c) (by omega)
  obtain ⟨f, hdeg, hf, hfc⟩ := extract_separator Y c Q U hQ hmon hz
  exact ⟨f, hdeg.trans (Nat.mul_le_mul_left 2 hU), hf, hfc⟩

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchSpecialization
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Specialization

open Set VPVNP VPVNP.CertificateReduction VPVNP.Crossing VPVNP.RankQuery

private theorem cast_augment {n m : ℕ} (R : Type*) [CommRing R]
    (M : Matrix (Fin n) (Fin m) ℤ) (v : Fin m → ℤ) :
    castMatrix R (augment M v) = augment (castMatrix R M) (fun j => (v j : R)) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> rfl

/-- Any prime preserving a maximal minor of the coefficient matrix preserves
membership of the target in its row span. -/
theorem rowSpan_of_not_dvd_minor {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ)
    (v : Fin m → ℤ)
    (hv : (fun j => (v j : ℚ)) ∈ Submodule.span ℚ (range (castMatrix ℚ M).row))
    (I : powersetCard (Fin n) (castMatrix ℚ M).rank)
    (J : powersetCard (Fin m) (castMatrix ℚ M).rank)
    (p : ℕ) [Fact p.Prime] (hp : ¬ (p : ℤ) ∣ compound _ M I J) :
    (fun j => (v j : ZMod p)) ∈ Submodule.span (ZMod p) (range (castMatrix (ZMod p) M).row) := by
  have hr : (castMatrix ℚ (augment M v)).rank ≤ (castMatrix ℚ M).rank := by
    rw [cast_augment, ← not_lt, rank_lt_augment_iff]
    exact not_not_intro hv
  have hn : compound _ (castMatrix (ZMod p) M) I J ≠ 0 := by
    rw [cast_compound]
    exact fun h => hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hle : (castMatrix ℚ M).rank ≤ (castMatrix (ZMod p) M).rank :=
    le_of_not_gt (fun hlt => hn (compound_eq_zero_of_rank_lt _ hlt I J))
  by_contra h
  have hlt := (rank_lt_augment_iff _ _).mpr h
  rw [← cast_augment] at hlt
  exact hlt.not_ge ((rank_mod_le_rat (augment M v) p).trans (hr.trans hle))

private theorem prime_size {a b e q p : ℕ} (hq : q ≤ 2 ^ a)
    (hp : p ≤ 2 * ((a+b)*q + e + 2)^2) :
    p ≤ 2 ^ (2*(a + Nat.clog 2 (a+b+e+2)) + 1) := by
  have hbase : (a+b)*q + e + 2 ≤ 2 ^ (a + Nat.clog 2 (a+b+e+2)) := calc
    (a+b)*q + e + 2 ≤ (a+b)*2^a + (e+2)*2^a := by
      have h := Nat.mul_le_mul_left (a+b) hq
      have h' := Nat.le_mul_of_pos_right (e+2) (by positivity : 0 < 2^a)
      omega
    _ = (a+b+e+2)*2^a := by ring
    _ ≤ 2 ^ Nat.clog 2 (a+b+e+2) * 2^a :=
      Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
    _ = _ := by rw [← pow_add, Nat.add_comm]
  refine hp.trans ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hbase 2)).trans ?_)
  rw [← pow_mul, Nat.mul_comm (a + _), pow_succ, Nat.mul_comm]

private theorem good_prime_fin {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ)
    (v : Fin m → ℤ) (exclusion : ℤ) (a b e : ℕ)
    (hn : n ≤ 2 ^ a) (hM : ∀ i j, (M i j).natAbs ≤ 2 ^ b)
    (hex : exclusion ≠ 0) (he : exclusion.natAbs ≤ 2 ^ e)
    (hv : (fun j => (v j : ℚ)) ∈ Submodule.span ℚ (range (castMatrix ℚ M).row)) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 ^ (2*(a + Nat.clog 2 (a+b+e+2)) + 1) ∧
      ¬ (p : ℤ) ∣ exclusion ∧
      (fun j => (v j : ZMod p)) ∈ Submodule.span (ZMod p) (range (castMatrix (ZMod p) M).row) := by
  let N := castMatrix ℚ M
  let q := N.rank
  have hq : q ≤ 2 ^ a := (by simpa [q] using N.rank_le_card_height : q ≤ n).trans hn
  obtain ⟨I, hI, _⟩ := exists_isolatedBasis ℚ N.row N.rank_eq_finrank_span_row
  obtain ⟨J, hJ, _⟩ := exists_isolatedBasis ℚ N.col N.rank_eq_finrank_span_cols
  have hIJ := (compound_ne_zero_iff N rfl I J).mpr ⟨hI, hJ⟩
  let D := compound q M I J
  have hD : D ≠ 0 := by
    intro h
    apply hIJ
    rw [cast_compound]
    change (D : ℚ) = 0
    rw [h, Int.cast_zero]
  have hsize : D.natAbs ≤ 2 ^ ((a+b)*q) := calc
    D.natAbs ≤ q.factorial * (2 ^ b)^q := natAbs_compound_le M _ hM I J
    _ ≤ (2 ^ a)^q * (2 ^ b)^q :=
      Nat.mul_le_mul_right _ (q.factorial_le_pow.trans (Nat.pow_le_pow_left hq q))
    _ = 2 ^ ((a+b)*q) := by rw [← mul_pow, ← pow_add, pow_mul]
  have hprod : (D * exclusion).natAbs ≤ 2 ^ ((a+b)*q + e) := by
    rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_le_mul hsize he
  obtain ⟨p, hp, hbound, havoid⟩ :=
    exists_small_prime_not_dvd_int (mul_ne_zero hD hex) hprod
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨p, hp, prime_size hq hbound, fun h => havoid (dvd_mul_of_dvd_right h _),
    rowSpan_of_not_dvd_minor M v hv I J p (fun h => havoid (dvd_mul_of_dvd_left h _))⟩

private theorem rowSpan_reindex {K I J I' J' : Type*} [Field K]
    (M : Matrix I J K) (v : J → K) (rows : I' ≃ I) (cols : J' ≃ J) :
    v ∘ cols ∈ Submodule.span K (range (M.submatrix rows cols).row) ↔
      v ∈ Submodule.span K (range M.row) := by
  let E := LinearEquiv.funCongrLeft K K cols
  change E v ∈ Submodule.span K (range ((E ∘ M.row) ∘ rows)) ↔ _
  rw [rows.surjective.range_comp, range_comp]
  change E v ∈ Submodule.span K (E.toLinearMap '' range M.row) ↔ _
  rw [← Submodule.map_span]
  constructor
  · rintro ⟨w, hw, he⟩
    exact E.injective he ▸ hw
  · exact fun hv => ⟨v, hv, rfl⟩

/-- Row relations survive scalar extension along any ring homomorphism. -/
theorem rowSpan_map {I J R S : Type*} [Fintype I] [CommRing R] [CommRing S]
    (M : Matrix I J R) (v : J → R) (f : R →+* S)
    (hv : v ∈ Submodule.span R (range M.row)) :
    f ∘ v ∈ Submodule.span S (range (M.map f).row) := by
  rw [← range_vecMulLinear] at hv ⊢
  obtain ⟨w, rfl⟩ := hv
  refine ⟨f ∘ w, ?_⟩
  funext j
  simp [Matrix.vecMul, dotProduct, Matrix.map_apply]

/-- With at most `2^a` rows, `b` bits per entry and a fixed exclusion integer
of absolute value at most `2^e`, one prime of the displayed size preserves
the target row relation over every field of that characteristic. -/
theorem exists_bounded_rowSpan_prime {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℤ) (v : J → ℤ) (exclusion : ℤ) (a b e : ℕ)
    (hn : Fintype.card I ≤ 2 ^ a) (hM : ∀ i j, (M i j).natAbs ≤ 2 ^ b)
    (hex : exclusion ≠ 0) (he : exclusion.natAbs ≤ 2 ^ e)
    (hv : (fun j => (v j : ℚ)) ∈ Submodule.span ℚ (range (M.map (Int.castRingHom ℚ)).row)) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 ^ (2*(a + Nat.clog 2 (a+b+e+2)) + 1) ∧
      ¬ (p : ℤ) ∣ exclusion ∧ ∀ (K : Type*) [Field K] [CharP K p],
      (fun j => (v j : K)) ∈ Submodule.span K (range (M.map (Int.castRingHom K)).row) := by
  classical
  let rows := (Fintype.equivFin I).symm
  let cols := (Fintype.equivFin J).symm
  obtain ⟨p, hp, hsize, hnot, hm⟩ := good_prime_fin (M.submatrix rows cols) (v ∘ cols)
    exclusion a b e hn (fun i j => hM _ _) hex he
    ((rowSpan_reindex (M.map (Int.castRingHom ℚ)) (fun j => (v j : ℚ)) rows cols).mpr hv)
  refine ⟨p, hp, hsize, hnot, ?_⟩
  intro K _ _
  let : Fact p.Prime := ⟨hp⟩
  have h := (rowSpan_reindex (M.map (Int.castRingHom (ZMod p))) (fun j => (v j : ZMod p))
    rows cols).mp hm
  have hh := rowSpan_map _ _ (ZMod.castHom (dvd_refl p) K) h
  simpa only [Function.comp_def, map_intCast, Int.coe_castRingHom,
    Matrix.map, Matrix.of_apply] using hh

end Specialization

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CrossingGadgetReduction
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.PaidIdentity

open MvPolynomial
open scoped Classical
variable {D m : ℕ} {K : Type*} [Field K] {ι : Type} [Fintype ι]

/-- For a fixed prime characteristic all fixed auxiliary constants and the
actual shortening are realized together over a single finite field. -/
theorem finiteFieldWith (e : PaidIdentity K D m) (aux : ι → K)
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ (E : Type) (_ : Field E) (_ : CharP E p) (_ : Finite E) (y : e.Entry ⊕ ι → E),
      Nonempty (PaidIdentity E D m) ∧ ∀ q : MvPolynomial (e.Entry ⊕ ι) ℤ,
        eval₂Hom (Int.castRingHom K) (Sum.elim e.entry aux) q = 0 →
          eval₂Hom (Int.castRingHom E) y q = 0 := by
  obtain ⟨E, _, _, _, y, hy, _⟩ := Specialization.exists_finiteField_realization K p (Fact.out : p.Prime)
    (Sum.elim e.entry aux) ∅ (by simp)
  exact ⟨E, inferInstance, inferInstance, inferInstance, y, ⟨e.specializeWith aux y hy⟩, hy⟩

/-- Outside a single finite set of rational primes, the shortening and all
fixed auxiliary gadgets admit a common good reduction of bounded extension degree. -/
theorem goodReductionWith [CharZero K] (e : PaidIdentity K D m) (aux : ι → K) :
    ∃ (d : ℤ) (B : ℕ), d ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ d →
      ∃ (E : Type) (_ : Field E) (_ : CharP E p) (_ : Finite E) (y : e.Entry ⊕ ι → E),
        Nat.card E ≤ p ^ B ∧ Nonempty (PaidIdentity E D m) ∧
          ∀ q : MvPolynomial (e.Entry ⊕ ι) ℤ,
            eval₂Hom (Int.castRingHom K) (Sum.elim e.entry aux) q = 0 →
              eval₂Hom (Int.castRingHom E) y q = 0 := by
  obtain ⟨d, B, hd, h⟩ := Specialization.exists_fixed_constants_reduction K (Sum.elim e.entry aux)
    ∅ (by simp)
  refine ⟨d, B, hd, ?_⟩
  intro p hp hpd
  obtain ⟨E, _, _, _, y, hcard, hy, _⟩ := h p hp hpd
  exact ⟨E, inferInstance, inferInstance, inferInstance, y, hcard, ⟨e.specializeWith aux y hy⟩, hy⟩

end Crossing.PaidIdentity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.PerronBounds
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

/-- The multiplier degree allowance obtained by substituting in a Perron
relation fits the paper's bound `H(d,t) = (2d)^(4(t+2))`. -/
theorem perronSimplexBound_le_paper_envelope {d t : ℕ} (hd : 3 ≤ d) :
    2 * (d + 1) * (perronSimplexBound (t + 1) (d + 1) + 1) ^ 2 ≤
      (2 * d) ^ (4 * (t + 2)) := by
  let b := 2 * d
  have hradix : 2 * (d + 2) ≤ b ^ 2 := by dsimp [b]; nlinarith
  have hcoef : 2 * (d + 1) ≤ b ^ 2 := by dsimp [b]; nlinarith
  have hpos : 1 ≤ (2 * (d + 2)) ^ (t + 1) := one_le_pow₀ (by omega)
  have hbase : perronSimplexBound (t + 1) (d + 1) + 1 ≤ b ^ (2 * (t + 1) + 1) := calc
    _ ≤ 3 * (2 * (d + 2)) ^ (t + 1) := by
      change 2 * (2 * (d + 2)) ^ (t + 1) + 1 ≤ _
      omega
    _ ≤ b * (b ^ 2) ^ (t + 1) :=
      Nat.mul_le_mul (by dsimp [b]; omega) (Nat.pow_le_pow_left hradix _)
    _ = _ := by rw [← pow_mul, pow_succ]; ac_rfl
  calc
    _ ≤ b ^ 2 * (b ^ (2 * (t + 1) + 1)) ^ 2 :=
      Nat.mul_le_mul hcoef (Nat.pow_le_pow_left hbase _)
    _ = b ^ (4 * (t + 2)) := by rw [← pow_mul, ← pow_add]; congr 1; omega

/-- The Perron degree has polynomial bit length even for input degrees of
polynomial bit length. -/
theorem polynomiallyBounded_clog_perronSimplexBound {m d : ℕ → ℕ} (hm : PolynomiallyBounded m)
    (hd : PolynomiallyBounded (fun n => Nat.clog 2 (d n))) :
    PolynomiallyBounded (fun n => Nat.clog 2 (perronSimplexBound (m n) (d n))) := by
  have hc := PolynomiallyBounded.clog (PolynomiallyBounded.const 2)
  exact PolynomiallyBounded.clog_mul hc (PolynomiallyBounded.clog_pow (PolynomiallyBounded.clog_mul hc
    (PolynomiallyBounded.clog_add hd (PolynomiallyBounded.clog (PolynomiallyBounded.const 1)))) hm)

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.EffectiveNullstellensatz
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

/-- Every inconsistent degree-`D` system in `n` variables has a certificate of the
explicit degree used in the paper. The equation count and the characteristic are arbitrary. -/
theorem effective_weakCertificateBound (E I : Type*) [Field E] [IsAlgClosed E] [Fintype I]
    {n D : ℕ} (hD : 3 ≤ D) :
    WeakCertificateBound E I n D ((2 * D) ^ (4 * (n + 2))) := by
  classical
  intro F hF hno
  obtain ⟨Q, hQ, hinj, hint⟩ := LinearNormalization.exists_linear_normalization
    (graphGenerator F) (graphGenerator_adjoin F hno)
  let T : MvPolynomial (Fin (n+1)) E := X 0
  let g : Fin ((n+1)+1) → MvPolynomial (Fin (n+1)) E := Fin.cons T Q
  have hd (j : Fin ((n+1)+1)) : (g j).totalDegree ≤ D+1 :=
    Fin.cases (by simp [g, T]) (fun i => graphGenerator_span_degree F hF (hQ i)) j
  obtain ⟨W, hW, hWdeg, hWzero⟩ := perron_relation g hd
  obtain ⟨U, hmonic, hzero, _, hdeg⟩ := monic_relation_of_relation Q T hinj (hint T) W hW hWzero
  obtain ⟨A, hA, hcert⟩ := graph_monic_certificate F hF Q hQ U (hdeg.trans hWdeg) hmonic hzero
  refine ⟨A, fun i => (hA i).trans ?_, hcert⟩
  apply le_trans _ (perronSimplexBound_le_paper_envelope hD)
  let B := perronSimplexBound (n + 1) (D + 1)
  change (D + 1) * B ≤ 2 * (D + 1) * (B + 1)^2
  exact Nat.mul_le_mul (by omega) (by nlinarith only [Nat.zero_le (B*B)])

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchFiberPins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate VPVNP.SliceGeometry

/-- Geometric equations of bounded degree can be cut to a nonempty finite set using
coordinate hyperplanes with constants in any sufficiently large subfield. -/
theorem finite_fiber_by_subfield_pins {K E I : Type*} [Field K] [Fintype K] [Field E]
    [IsAlgClosed E] [Algebra K E] [Fintype I] {t d : ℕ} (hd : 3 ≤ d)
    (F : I → MvPolynomial (Fin t) E) (hF : ∀ j, (F j).totalDegree ≤ d)
    (hsol : ∃ x : Fin t → E, ∀ j, eval x (F j) = 0) (hK : fiberPinBound t d < Fintype.card K) :
    ∃ (s : Finset (Fin t)) (a : Fin t → K),
      let V := pinnedPoints {y : Fin t → E | ∀ j, eval y (F j) = 0} s a
      V.Nonempty ∧ V.Finite ∧ V.ncard ≤ fiberPinBound t d ^ t := by
  let W := {y : Fin t → E | ∀ j, eval y (F j) = 0}
  let H := (2 * d) ^ (4 * (t + 2))
  have hbound : 2 * Fintype.card (BoundedMonomial t (H + d)) ≤ fiberPinBound t d :=
    Nat.mul_le_mul_left _ (card_boundedMonomial_le t (H + d))
  apply exists_finite_pinned_slice W hsol _ (by unfold fiberPinBound projectionBound; positivity) hK
  intro s a i
  let A : Fin t → E := fun j ↦ algebraMap K E (a j)
  have hpin : pinnedPoints W s a =
      pinnedPoints {y : Fin t → E | ∀ j, aeval y (F j) = 0} s A := by
    ext x
    simp only [pinnedPoints, W, A, aeval_eq_eval, Algebra.algebraMap_self, RingHom.id_apply]
  let G := geometricPinnedEquations (E := E) F s A
  let M := coordinatePencil G i H (H + d)
  let N := augmentedCoordinatePencil G i H (H + d)
  have he : coordinateImage (pinnedPoints W s a) i =
      {c | (M.map (Polynomial.eval c)).rank < (N.map (Polynomial.eval c)).rank} := by
    rw [hpin]
    exact Set.ext fun c ↦ mem_pinnedCoordinateImage_iff_rank_lt F s A i c hF (by omega)
      (effective_weakCertificateBound E _ hd)
  rw [he]
  exact (boundedOrCobounded_rank_lt M N (coordinatePencil_degree_le G i H (H + d))
    (augmentedCoordinatePencil_degree_le G i H (H + d))).imp
    (fun ⟨hf, hc⟩ ↦ ⟨hf, hc.trans hbound⟩) (fun ⟨hf, hc⟩ ↦ ⟨hf, hc.trans hbound⟩)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchSpecializationBoundedClosure
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace BranchSpecialization

open MvPolynomial
open scoped Matrix

/-- A characteristic-zero image-closure inclusion gives, at one prime avoiding the
exclusion, every relation up to the specified degree over every infinite field of that
characteristic. The target coordinate count does not enter the bound for the prime. -/
theorem exists_prime_preserving_bounded_equations {ι σ E : Type*}
    [Finite ι] [Fintype σ] [Field E] [CharZero E] (Y : ι → MvPolynomial σ ℤ) (c : ι → ℤ)
    (d D b e : ℕ) (z : ℤ) (hz : z ≠ 0) (hzbound : z.natAbs ≤ 2 ^ e)
    (hd : ∀ i, (Y i).totalDegree ≤ d) (hb : ∀ i, coefficientNorm (Y i) ≤ 2 ^ b)
    (hc : Int.castRingHom E ∘ c ∈ imageClosure (polynomialImage
      (fun i => map (Int.castRingHom E) (Y i)))) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 ^ primeExponent (Fintype.card σ) d D b e ∧
      ¬ (p : ℤ) ∣ z ∧ ∀ (K : Type*) [Field K] [CharP K p] [Infinite K],
      ∀ q : MvPolynomial ι K, q.totalDegree ≤ D →
        (∀ y ∈ polynomialImage (fun i => map (Int.castRingHom K) (Y i)), eval y q = 0) →
        eval (Int.castRingHom K ∘ c) q = 0 := by
  let f : ℚ →+* E := Rat.castHom E
  have hf : f.comp (Int.castRingHom ℚ) = Int.castRingHom E := Subsingleton.elim _ _
  have hq (i : ι) : (map (Int.castRingHom ℚ) (Y i)).totalDegree ≤ d :=
    (Finset.sup_mono (support_map_subset _ _)).trans (hd i)
  have he : f ∘ (Int.castRingHom ℚ ∘ c) = Int.castRingHom E ∘ c := by
    funext i
    exact DFunLike.congr_fun hf (c i)
  have hrow := rowExpression_of_mem_imageClosure_extension f D
    (fun i => map (Int.castRingHom ℚ) (Y i)) hq (Int.castRingHom ℚ ∘ c)
    (by simpa only [he, map_map, hf] using hc)
  rw [relationMatrix_map, pointRow_map] at hrow
  have hspan : ((Int.castRingHom ℚ) ∘ pointRow c D) ∈ Submodule.span ℚ
      (Set.range ((relationMatrix Y d D).map (Int.castRingHom ℚ)).row) := by
    rw [← range_vecMulLinear]
    exact hrow
  obtain ⟨p, hp, hbound, hnot, hK⟩ :=
    Specialization.exists_bounded_rowSpan_prime (relationMatrix Y d D) (pointRow c D) z
      (Nat.clog 2 (d * D + 1) * Fintype.card σ) (b * D) e
      (relationMatrix_row_bound σ d D) (relationMatrix_entry_bound Y d D b hb) hz hzbound hspan
  refine ⟨p, hp, hbound, hnot, ?_⟩
  intro K _ _ _ q hdegree hvan
  have hr := hK K
  rw [← range_vecMulLinear] at hr
  apply vanishes_of_rowExpression (d := d) _ _ _ q hdegree hvan
  rw [relationMatrix_map, pointRow_map]
  exact hr

end BranchSpecialization

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchSpecializationClosure
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace BranchSpecialization

open MvPolynomial VPVNP.RadicalCertificate

/-- A bounded list of degrees suffices to detect membership in the whole image closure.
The target coordinate dimension can exceed the number of parameters by any amount. -/
theorem mem_imageClosure_of_bounded_equations {ι σ K : Type*} [Finite ι] [Fintype σ]
    [Field K] [Infinite K] (Y : ι → MvPolynomial σ K) (c : ι → K) {d : ℕ}
    (hd : ∀ i, (Y i).totalDegree ≤ d)
    (hb : ∀ q : MvPolynomial ι K, q.totalDegree ≤ separatingDegree (Fintype.card σ) d →
      (∀ y ∈ polynomialImage Y, eval y q = 0) → eval c q = 0) :
    c ∈ imageClosure (polynomialImage Y) := by
  classical
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin σ
  let Y' (i : ι) := rename e (Y i)
  have he : polynomialImage Y' = polynomialImage Y := polynomialImage_rename e Y
  have hd' (i : ι) : (Y' i).totalDegree ≤ d := (totalDegree_rename_le e _).trans (hd i)
  intro q hq
  by_contra hc
  have hq' : aeval Y' q = 0 := (vanishes_on_polynomialImage_iff _ _).1 (he.symm ▸ hq)
  obtain ⟨f, hdeg, hf, hfc⟩ := Branch.bounded_separating_relation Y' c hd' q hq' hc
  have hvan := (vanishes_on_polynomialImage_iff _ _).2 hf
  rw [he] at hvan
  exact one_ne_zero (hfc.symm.trans (hb f hdeg hvan))

/-- Lemma 9.1's image-closure transfer. From an integral point in the image closure
over any characteristic-zero field one obtains a single prime avoiding the prescribed
integer. The image-closure inclusion holds over every infinite field of that prime
characteristic, in particular over the algebraic closure of the residue field. -/
theorem exists_prime_preserving_imageClosure {ι σ E : Type*}
    [Finite ι] [Fintype σ] [Field E] [CharZero E] (Y : ι → MvPolynomial σ ℤ) (c : ι → ℤ)
    (d b e : ℕ) (z : ℤ) (hz : z ≠ 0) (hzbound : z.natAbs ≤ 2 ^ e)
    (hd : ∀ i, (Y i).totalDegree ≤ d) (hb : ∀ i, coefficientNorm (Y i) ≤ 2 ^ b)
    (hc : Int.castRingHom E ∘ c ∈ imageClosure (polynomialImage
      (fun i => map (Int.castRingHom E) (Y i)))) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 ^ primeExponent (Fintype.card σ) d
      (separatingDegree (Fintype.card σ) d) b e ∧ ¬ (p : ℤ) ∣ z ∧
      ∀ (K : Type*) [Field K] [CharP K p] [Infinite K],
        Int.castRingHom K ∘ c ∈ imageClosure (polynomialImage
          (fun i => map (Int.castRingHom K) (Y i))) := by
  obtain ⟨p, hp, hsize, hnot, hvan⟩ :=
    exists_prime_preserving_bounded_equations Y c d (separatingDegree (Fintype.card σ) d)
      b e z hz hzbound hd hb hc
  refine ⟨p, hp, hsize, hnot, ?_⟩
  intro K _ _ _
  apply mem_imageClosure_of_bounded_equations (d := d) _ _ _ (hvan K)
  exact fun i => (Finset.sup_mono (support_map_subset _ _)).trans (hd i)

end BranchSpecialization

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchSpecializationBits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace BranchSpecialization

open VPVNP PolynomiallyBounded

/-- Polynomial parameter dimension and polynomial logarithms of the degree
and height allowances suffice for the row-specialization prime. -/
theorem polynomiallyBounded_primeExponent {h d D b e : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hd : PolynomiallyBounded fun n => Nat.clog 2 (d n))
    (hD : PolynomiallyBounded fun n => Nat.clog 2 (D n))
    (hb : PolynomiallyBounded fun n => Nat.clog 2 (b n))
    (he : PolynomiallyBounded fun n => Nat.clog 2 (e n)) :
    PolynomiallyBounded fun n => primeExponent (h n) (d n) (D n) (b n) (e n) := by
  have ha := (clog_add (clog_mul hd hD) (.clog (.const 1))).mul hh
  exact ((PolynomiallyBounded.const 2).mul (ha.add
      (clog_add (clog_add (clog_add ha.clog (clog_mul hb hD)) he) (.clog (.const 2))))).add (.const 1)

/-- With the effective separating degree in `h+1` parameters, the resulting
prime exponent is still polynomially bounded. -/
theorem polynomiallyBounded_perron_primeExponent {h d b e : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hd : PolynomiallyBounded fun n => Nat.clog 2 (d n))
    (hb : PolynomiallyBounded fun n => Nat.clog 2 (b n))
    (he : PolynomiallyBounded fun n => Nat.clog 2 (e n)) :
    PolynomiallyBounded fun n => primeExponent (h n) (d n)
      (2 * RadicalCertificate.perronSimplexBound (h n + 1) (d n + 1)) (b n) (e n) := by
  apply polynomiallyBounded_primeExponent hh hd _ hb he
  exact PolynomiallyBounded.clog_mul (.clog (.const 2))
    (RadicalCertificate.polynomiallyBounded_clog_perronSimplexBound (hh.add (.const 1))
      (PolynomiallyBounded.clog_add hd (.clog (.const 1))))

end BranchSpecialization

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchSpecializationParse
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseTable

open MvPolynomial VPVNP BranchSpecialization

/-- Every entry of the universal coefficient map has parameter degree at most
twice the output degree minus one. -/
theorem table_degree_le (V : Type*) [Fintype V] (k s : ℕ) (e : DegreeMonomial V (k + 1)) :
    (table V k s e).totalDegree ≤ 2 * k + 1 :=
  coordinate_degree (Fin.last k) (0 : State V s) e.val

/-- The binary coefficient height bound follows from counting all ordered parses,
including the terms of the table for monomials with repeated variables. -/
theorem table_norm_le (V : Type*) [Fintype V] (k s : ℕ) (e : DegreeMonomial V (k + 1)) :
    coefficientNorm (table V k s e) ≤ 2 ^ tableHeightExponent (Fintype.card V) k s := by
  have h := coordinate_norm_le (Fin.last k) (0 : State V s) e.val
  rw [← intCast_coefficientNorm] at h
  have h' : coefficientNorm (table V k s e) ≤
      4 ^ k * (Fintype.card V + s + 1) ^ (2 * k) * Fintype.card V ^ (k + 1) := by
    simpa only [table, State, Fintype.card_fin, Fin.val_last] using Int.ofNat_le.mp h
  calc
    _ ≤ _ := h'
    _ ≤ 4 ^ k * (2 ^ (Fintype.card V + s + 1)) ^ (2 * k) *
          (2 ^ Fintype.card V) ^ (k + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _))
        (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _)
    _ = _ := by simp only [tableHeightExponent, pow_add, pow_mul]; norm_num

/-- A geometric border circuit over any ground field gives the image-closure
hypothesis of Section 9 with the integral coefficient vector of the input. -/
theorem tableClosure_of_borderApprox_int {F V : Type*} [Field F] [Fintype V]
    (p : MvPolynomial V ℤ) (k s : ℕ)
    (hp : BorderApprox (k + 1) s (map (Int.castRingHom F) p)) :
    Int.castRingHom (AlgebraicClosure F) ∘ coeffVector (k + 1) p ∈ imageClosure
      (polynomialImage (fun i => map (Int.castRingHom (AlgebraicClosure F)) (table V k s i))) := by
  have hc : (algebraMap F (AlgebraicClosure F)).comp (Int.castRingHom F) =
      Int.castRingHom (AlgebraicClosure F) := Subsingleton.elim _ _
  rw [BorderApprox, map_map, hc] at hp
  have h := geometricApprox_mem_tableClosure V hp
  simpa only [polynomialImage, coeffVector_map, eval_map] using h

/-- With a characteristic-zero border circuit, the entire reduced degree-component
vector lies in the image closure of the universal table at a prime avoiding the
fixed bad denominators. The same prime works for every infinite extension. -/
theorem exists_prime_preserving_tableClosure {F V : Type*} [Field F] [CharZero F] [Fintype V]
    (p : MvPolynomial V ℤ) (k s e : ℕ) (z : ℤ) (hz : z ≠ 0) (he : z.natAbs ≤ 2 ^ e)
    (hp : BorderApprox (k + 1) s (map (Int.castRingHom F) p)) :
    ∃ t : ℕ, t.Prime ∧ t ≤ 2 ^ tablePrimeExponent V k s e ∧ ¬ (t : ℤ) ∣ z ∧
      ∀ (K : Type*) [Field K] [CharP K t] [Infinite K],
        Int.castRingHom K ∘ coeffVector (k + 1) p ∈ imageClosure (polynomialImage
          (fun i => map (Int.castRingHom K) (table V k s i))) :=
  exists_prime_preserving_imageClosure (E := AlgebraicClosure F) (table V k s)
    (coeffVector (k + 1) p) _ _ e z hz he (table_degree_le V k s) (table_norm_le V k s)
    (tableClosure_of_borderApprox_int p k s hp)

/-- A single polynomial bounds the prime bit length for all parse tables whose
individual numeric parameters are at most `M`. The table may be chosen
nonuniformly, and the sizes `M` need not run through all natural numbers. -/
theorem exists_uniform_tablePrimeExponent_bound :
    ∃ A C : ℕ, ∀ (V : Type*) [Fintype V] (k s e M : ℕ),
      Fintype.card V ≤ M → k ≤ M → s ≤ M → e ≤ M → tablePrimeExponent V k s e ≤ A * (M + 1) ^ C := by
  let states (M : ℕ) := M + M + 1
  let count (M : ℕ) := states M * M + (M + 1) ^ 2 * states M ^ 3
  let degree (M : ℕ) := 2 * M + 1
  let cost (M : ℕ) := primeExponent (count M) (degree M) (separatingDegree (count M) (degree M))
    (tableHeightExponent M M M) M
  have hi := PolynomiallyBounded.id
  have hs := (hi.add hi).add (.const 1)
  have hh := (hs.mul hi).add (((hi.add (.const 1)).pow 2).mul (hs.pow 3))
  have ht := (PolynomiallyBounded.const 2).mul hi
  have hcost : PolynomiallyBounded cost := polynomiallyBounded_perron_primeExponent hh
    (ht.add (.const 1)).clog ((ht.add (hs.mul ht)).add (hi.mul (hi.add (.const 1)))).clog hi.clog
  obtain ⟨A, C, hAC⟩ := hcost.exists_global_bound
  refine ⟨A, C, fun V _ k s e M hv hk hs he => LE.le.trans ?_ (hAC M)⟩
  let h := Fintype.card (GrammarLabel V (State V s) (k + 1))
  have hcard : h ≤ count M := (parameter_count_le V k s).trans (by dsimp [count, states]; gcongr)
  have hdeg : 2 * k + 1 ≤ degree M := by dsimp [degree]; omega
  have hsep : separatingDegree h (2 * k + 1) ≤ separatingDegree (count M) (degree M) := by
    dsimp [separatingDegree, RadicalCertificate.perronSimplexBound, RadicalCertificate.perronRadius]
    gcongr
    omega
  have hheight : tableHeightExponent (Fintype.card V) k s ≤ tableHeightExponent M M M := by
    dsimp [tableHeightExponent]
    gcongr
  change primeExponent h (2 * k + 1) (separatingDegree h (2 * k + 1)) _ _ ≤ _
  dsimp only [cost, primeExponent]
  gcongr

end ParseTable

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveGraphDimension
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- The coordinate algebra map agrees with the chart equations used for the graph fiber. -/
theorem graphChartAlgHom_toRingHom {σ ι K : Type*} [Field K] (Y : ι → MvPolynomial σ K)
    (k : Option σ) : (graphChartAlgHom Y k).toRingHom = graphChartMap Y k := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change aeval _ (C a) = eval₂Hom _ _ (C a)
    rw [aeval_C, eval₂Hom_C, RingHom.comp_apply]
    change algebraMap K (ParameterField σ K) a = algebraMap _ _ (eval₂Hom C Y (C a))
    rw [eval₂Hom_C, IsScalarTower.algebraMap_apply K (MvPolynomial σ K) (ParameterField σ K)]
    rfl
  · intro i
    change aeval _ (X i) = eval₂Hom _ _ (X i)
    rw [aeval_X, eval₂Hom_X']

/-- The rational function field of the graph chart is the full parameter field. -/
theorem chart_fraction_field {σ ι K : Type*} [Field K] (Y : ι → MvPolynomial σ K)
    (k : Option σ) (hk : homogeneousParameters σ K k ≠ 0) :
    IsFractionRing (graphChartAlgHom Y k).range (ParameterField σ K) := by
  let S := (graphChartAlgHom Y k).range
  let T := IntermediateField.adjoin K (S : Set (ParameterField σ K))
  let u := homogeneousParameters σ K
  have hratio (j : Option σ) : u j / u k ∈ T :=
    IntermediateField.subset_adjoin K _ ⟨X (.inl j), aeval_X _ _⟩
  have hX (i : σ) : algebraMap (MvPolynomial σ K) (ParameterField σ K) (X i) ∈ T := by
    have h := T.div_mem (hratio (some i)) (hratio none)
    change u (some i) / u k / (1 / u k) ∈ T at h
    rw [div_div_div_cancel_right₀ hk, div_one] at h
    exact h
  have hpoly (p : MvPolynomial σ K) : algebraMap _ (ParameterField σ K) p ∈ T := by
    induction p using MvPolynomial.induction_on with
    | C a => exact T.algebraMap_mem a
    | add p q hp hq => simpa only [map_add] using T.add_mem hp hq
    | mul_X p i hp => simpa only [map_mul] using T.mul_mem hp (hX i)
  apply IsFractionRing.of_field
  intro z
  obtain ⟨p, q, _, he⟩ := IsFractionRing.div_surjective (MvPolynomial σ K) z
  have h : z ∈ T := he ▸ T.div_mem (hpoly p) (hpoly q)
  obtain ⟨x, hx, y, hy, eq⟩ := IntermediateField.mem_adjoin_iff_div.mp h
  rw [Algebra.adjoin_eq] at hx hy
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, eq⟩

/-- Each graph chart on a nonzero homogeneous parameter has dimension exactly
the number of independent parameters, regardless of the output dimension. -/
theorem chart_dimension {σ ι K : Type*} [Field K] [Finite σ] [Finite ι]
    (Y : ι → MvPolynomial σ K) (k : Option σ) (hk : homogeneousParameters σ K k ≠ 0) :
    ringKrullDim (graphChartAlgHom Y k).range = Nat.card σ := by
  classical
  let S := (graphChartAlgHom Y k).range
  have : Algebra.FiniteType K S := .of_surjective (graphChartAlgHom Y k).rangeRestrict
    (graphChartAlgHom Y k).rangeRestrict_surjective
  obtain ⟨n, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K S
  let R := MvPolynomial (Fin n) K
  let : Algebra R S := g.toRingHom.toAlgebra
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : Algebra.IsIntegral R S := ⟨hint⟩
  have : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  let L := ParameterField σ K
  have : IsFractionRing S L := chart_fraction_field Y k hk
  have : Algebra.IsAlgebraic S L := IsLocalization.isAlgebraic L (nonZeroDivisors S)
  have : Algebra.IsAlgebraic (MvPolynomial σ K) L :=
    IsLocalization.isAlgebraic L (nonZeroDivisors (MvPolynomial σ K))
  let := Fintype.ofFinite σ
  have hA : IsTranscendenceBasis K (algebraMap R S ∘ X) :=
    (IsTranscendenceBasis.mvPolynomial (Fin n) K).algebraMap_comp
  have hB : IsTranscendenceBasis K (algebraMap S L ∘ algebraMap R S ∘ X) := hA.algebraMap_comp
  have hC : IsTranscendenceBasis K (algebraMap (MvPolynomial σ K) L ∘ X) :=
    (IsTranscendenceBasis.mvPolynomial σ K).algebraMap_comp
  have hcard := hB.lift_cardinalMk_eq hC
  have he : n = Nat.card σ := by simpa using hcard
  obtain ⟨m, hm, _⟩ := (⊥ : Ideal S).exists_le_maximal bot_ne_top
  exact (dimension_of_normalization m n g hinj hint).2.trans (congrArg _ he)

/-- The dimension requirement in the local height argument for (9.1) holds at
every closed point of the graph chart times the parameter line. -/
theorem chart_deformation_height {σ ι K : Type*} [Field K] [Finite σ] [Finite ι]
    (Y : ι → MvPolynomial σ K) (k : Option σ) (hk : homogeneousParameters σ K k ≠ 0)
    (m : Ideal (Polynomial (graphChartAlgHom Y k).range)) [m.IsMaximal] :
    Ideal.height (R := Polynomial (graphChartAlgHom Y k).range) m = (Nat.card σ : ℕ∞) + 1 := by
  have : Algebra.FiniteType K (graphChartAlgHom Y k).range :=
    .of_surjective (graphChartAlgHom Y k).rangeRestrict (graphChartAlgHom Y k).rangeRestrict_surjective
  have : IsNoetherianRing (graphChartAlgHom Y k).range := Algebra.FiniteType.isNoetherianRing K _
  have : Algebra.FiniteType K (Polynomial (graphChartAlgHom Y k).range) :=
    Algebra.FiniteType.trans (S := (graphChartAlgHom Y k).range) inferInstance inferInstance
  have h := affineDomain_point_height (K := K) (A := Polynomial (graphChartAlgHom Y k).range) m
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, chart_dimension Y k hk] at h
  exact_mod_cast h

/-- The deformed slices have a horizontal affine curve through the retained
isolated point on the actual graph chart. -/
theorem exists_chart_curve {σ ι K : Type*} [Field K] [Finite σ] [Finite ι]
    (Y : ι → MvPolynomial σ K) (k : Option σ) (hk : homogeneousParameters σ K k ≠ 0)
    (eqns : Finset (Polynomial (graphChartAlgHom Y k).range)) (count : eqns.card ≤ Nat.card σ)
    (m : Ideal (Polynomial (graphChartAlgHom Y k).range)) [m.IsMaximal]
    (isolated : m ∈ (Ideal.span (eqns : Set _) ⊔ Ideal.span {Polynomial.X}).minimalPrimes) :
    ∃ (P : Ideal (Polynomial (graphChartAlgHom Y k).range)),
      P ∈ (Ideal.span (eqns : Set _)).minimalPrimes ∧ P < m ∧
      ringKrullDim (ComponentRing (A := Polynomial (graphChartAlgHom Y k).range) P) = 1 ∧
      Function.Injective (Polynomial.aeval (R := K) (Ideal.Quotient.mk (R := Polynomial (graphChartAlgHom Y k).range) P Polynomial.X)) := by
  have : Algebra.FiniteType K (graphChartAlgHom Y k).range := .of_surjective
    (graphChartAlgHom Y k).rangeRestrict (graphChartAlgHom Y k).rangeRestrict_surjective
  have : Algebra.FiniteType K (Polynomial (graphChartAlgHom Y k).range) :=
    Algebra.FiniteType.trans (S := (graphChartAlgHom Y k).range) inferInstance inferInstance
  apply exists_affine_curve (K := K) (A := Polynomial (graphChartAlgHom Y k).range)
    eqns Polynomial.X m isolated
  rw [chart_deformation_height Y k hk]
  exact_mod_cast (Nat.lt_succ_of_le count)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchGraphBadLocus
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {I K : Type*} [Field K] {m d e : ℕ}

/-- Evaluation at the generic parameters is the fraction-field inclusion. -/
theorem eval_affineParameter (p : MvPolynomial (Fin m) K) :
    aeval (affineParameter m K) p = algebraMap _ (ParameterField (Fin m) K) p := by
  let inc := IsScalarTower.toAlgHom K (MvPolynomial (Fin m) K) (ParameterField (Fin m) K)
  have h : aeval (affineParameter m K) = inc := by ext j; simp [inc, affineParameter]
  exact AlgHom.congr_fun h p

/-- In a graph chart all ratios and outputs have one denominator of degree at most one
and numerators of degree at most one more than the table degree. -/
theorem graphValues_rational (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (hY : ∀ i, (Y i).totalDegree ≤ d) :
    ∃ (den : MvPolynomial (Fin m) K) (num : Option (Fin m) ⊕ I → MvPolynomial (Fin m) K),
      aeval (affineParameter m K) den ≠ 0 ∧ den.totalDegree ≤ 1 ∧
      (∀ j, (num j).totalDegree ≤ d+1) ∧ ∀ j,
      graphValues Y k j * aeval (affineParameter m K) den = aeval (affineParameter m K) (num j) := by
  let u : Option (Fin m) → MvPolynomial (Fin m) K := fun j => j.elim 1 X
  let inc := algebraMap (MvPolynomial (Fin m) K) (ParameterField (Fin m) K)
  have hu (j) : inc (u j) = homogeneousParameters (Fin m) K j := by
    cases j <;> simp [inc, u, homogeneousParameters]
  have hn (j) : inc (u j) ≠ 0 := by
    apply (map_ne_zero_iff inc (IsFractionRing.injective _ _)).mpr
    cases j <;> simp [u]
  have hd (j) : (u j).totalDegree ≤ 1 := by cases j <;> simp [u]
  refine ⟨u k, Sum.elim u (fun i => Y i * u k), by rw [eval_affineParameter]; exact hn k, hd k, ?_, ?_⟩
  · rintro (j | i)
    · exact (hd j).trans (by omega)
    · exact (totalDegree_mul ..).trans (Nat.add_le_add (hY i) (hd k))
  · rintro (j | i)
    · simp only [eval_affineParameter, Sum.elim_inl, graphValues]
      change _ / _ * inc (u k) = inc (u j)
      rw [← hu, ← hu, div_mul_cancel₀ _ (hn k)]
    · simp only [eval_affineParameter, Sum.elim_inr, graphValues, genericTable, RingHom.comp_apply,
        eval₂Hom_X', map_mul]

/-- An explicit bounded target equation avoids the image of the zero locus of `δ`
on the entire graph chart. It suffices to check `δ` at the generic chart parameters. -/
theorem graphChart_bad_locus [Infinite K] (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (hY : ∀ i, (Y i).totalDegree ≤ d) (δ : MvPolynomial (Option (Fin m) ⊕ I) K)
    (ψ : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K) (hδ : graphChartMap Y k δ ≠ 0)
    (hδd : δ.totalDegree ≤ e) (hψd : ∀ j, (ψ j).totalDegree ≤ e) :
    ∃ f : MvPolynomial (Fin m) K, f ≠ 0 ∧ f.totalDegree ≤ perronSimplexBound (m+1) (e*(d+1)+1) ∧
      ∃ q : MvPolynomial (Option (Fin m) ⊕ I) K, graphChartMap Y k (aeval ψ f - δ*q) = 0 := by
  have eq (p : MvPolynomial (Option (Fin m) ⊕ I) K) :
      aeval (graphValues Y k) p = graphChartMap Y k p := by rw [← graphChartAlgHom_toRingHom]; rfl
  obtain ⟨den, num, hd, hdd, hn, hg⟩ := graphValues_rational Y k hY
  obtain ⟨f, hf, hfd, q, he⟩ := rational_chart_bad_locus (affineParameter m K) (graphValues Y k)
    den num hd (hdd.trans (by omega)) hn hg δ ψ (eq δ ▸ hδ) hδd hψd
  exact ⟨f, hf, hfd, q, (eq _) ▸ he⟩

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchChartIndependent
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {m : ℕ} {K I : Type*} [Field K]

/-- Evaluation of any rational relation at a point off its common denominator. -/
theorem specialize_rational_relation (den : MvPolynomial (Fin m) K)
    (num : I → MvPolynomial (Fin m) K) (hd : den ≠ 0) (p : MvPolynomial I K)
    (hp : aeval (fun i => algebraMap _ (ParameterField (Fin m) K) (num i) /
      algebraMap _ _ den) p = 0) (z : Fin m → K) (hz : eval z den ≠ 0) :
    eval (fun i => eval z (num i) / eval z den) p = 0 := by
  let inc := algebraMap (MvPolynomial (Fin m) K) (ParameterField (Fin m) K)
  let n := p.totalDegree
  let F := clearedSubstitution den num n p
  have hinc := IsFractionRing.injective (MvPolynomial (Fin m) K) (ParameterField (Fin m) K)
  have hden : inc den ≠ 0 := (map_ne_zero_iff inc hinc).mpr hd
  have hF : F = 0 := by
    apply hinc
    change inc F = inc 0
    rw [map_zero, ← eval_affineParameter]
    rw [eval_clearedSubstitution (affineParameter m K) (fun i => inc (num i) / inc den) den num
      (fun i => by rw [eval_affineParameter, eval_affineParameter]; exact div_mul_cancel₀ _ hden) p le_rfl,
      hp, zero_mul]
  have he := eval_clearedSubstitution z (fun i => eval z (num i) / eval z den) den num
    (fun i => div_mul_cancel₀ _ hz) p le_rfl
  change eval z F = eval _ p * (eval z den)^n at he
  rw [hF, map_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right (pow_ne_zero _ hz)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveGraphCoordinates
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {σ ι K L : Type*} [Field K] [Field L] [Algebra K L]
variable (Y : ι → MvPolynomial σ K) (k : Option σ)

private theorem ratio_val (j : Option σ) :
    (chartRatio Y k j).val = homogeneousParameters σ K j / homogeneousParameters σ K k :=
  aeval_X _ _

private theorem output_val (i : ι) :
    (chartOutput Y k i).val = algebraMap _ (ParameterField σ K) (Y i) := by
  calc
    (chartOutput Y k i).val = genericTable Y (X i) := aeval_X _ _
    _ = _ := congrArg (algebraMap _ _) (eval₂Hom_X' C Y i)

private theorem clear_chart_denominator (φ : ChartRing Y k →ₐ[K] L)
    (hd : φ (chartRatio Y k none) ≠ 0) (p : MvPolynomial σ K) :
    ∃ (n : ℕ) (r : ChartRing Y k),
      r.val = algebraMap _ _ p * (chartRatio Y k none).val ^ n ∧
      φ r = aeval (chartParameters Y k φ) p * φ (chartRatio Y k none) ^ n := by
  let d := chartRatio Y k none
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, algebraMap K (ChartRing Y k) a, ?_, ?_⟩
    · simp only [pow_zero, mul_one]
      rfl
    · rw [aeval_C, AlgHom.commutes, pow_zero, mul_one]
  | add p q hp hq =>
    obtain ⟨n, r, hr, er⟩ := hp
    obtain ⟨m, s, hs, es⟩ := hq
    refine ⟨n+m, r * d^m + s * d^n, ?_, ?_⟩
    · simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, hr, hs, map_add,
        pow_add, d]
      ring
    · simp only [map_add, map_mul, map_pow, er, es, pow_add, d]
      ring
  | mul_X p i hp =>
    obtain ⟨n, r, hr, er⟩ := hp
    refine ⟨n+1, r * chartRatio Y k (some i), ?_, ?_⟩
    · simp only [Subalgebra.coe_mul, hr, ratio_val, homogeneousParameters, Option.elim, map_mul,
        pow_succ, div_eq_mul_inv]
      ring
    · simp only [map_mul, er, aeval_X, chartParameters, pow_succ, div_eq_mul_inv]
      rw [show φ (chartRatio Y k none) ^ n * φ (chartRatio Y k none) =
        φ (chartRatio Y k none) * φ (chartRatio Y k none) ^ n by ring]
      field_simp

/-- Specialization on the finite-parameter chart preserves every output
coefficient of the original polynomial table. -/
theorem chartOutput_specializes (φ : ChartRing Y k →ₐ[K] L)
    (hd : φ (chartRatio Y k none) ≠ 0) (i : ι) :
    φ (chartOutput Y k i) = aeval (chartParameters Y k φ) (Y i) := by
  obtain ⟨n, r, hr, er⟩ := clear_chart_denominator Y k φ hd (Y i)
  have h : r = chartOutput Y k i * chartRatio Y k none ^ n := by
    apply Subtype.ext
    rw [hr, Subalgebra.coe_mul, Subalgebra.coe_pow, output_val]
  rw [h, map_mul, map_pow] at er
  exact mul_right_cancel₀ (pow_ne_zero _ hd) er

/-- Every specialized chart coordinate is in the field generated by the
recovered affine parameters. -/
theorem chart_image_in_field (hk : homogeneousParameters σ K k ≠ 0)
    (φ : ChartRing Y k →ₐ[K] L) (hd : φ (chartRatio Y k none) ≠ 0)
    (T : IntermediateField K L) (hx : ∀ i, chartParameters Y k φ i ∈ T) :
    ∀ r : ChartRing Y k, φ r ∈ T := by
  have key : chartRatio Y k k = 1 := Subtype.ext ((ratio_val Y k k).trans (div_self hk))
  have hden : φ (chartRatio Y k none) ∈ T := by
    cases k with
    | none => rw [key, map_one]; exact T.one_mem
    | some l =>
      have h := T.inv_mem (hx l)
      simpa [chartParameters, key] using h
  have ratio (j : Option σ) : φ (chartRatio Y k j) ∈ T := by
    cases j with
    | none => exact hden
    | some i =>
      have h := T.mul_mem (hx i) hden
      simpa [chartParameters, div_mul_cancel₀ _ hd] using h
  have values (p : MvPolynomial σ K) : aeval (chartParameters Y k φ) p ∈ T := by
    induction p using MvPolynomial.induction_on with
    | C a => rw [aeval_C]; exact T.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact T.add_mem hp hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact T.mul_mem hp (hx i)
  intro r
  obtain ⟨p, rfl⟩ := (graphChartAlgHom Y k).rangeRestrict_surjective r
  induction p using MvPolynomial.induction_on with
  | C a =>
    change φ ((graphChartAlgHom Y k).rangeRestrict (algebraMap K _ a)) ∈ T
    rw [AlgHom.commutes, AlgHom.commutes]
    exact T.algebraMap_mem a
  | add p q hp hq => rw [map_add, map_add]; exact T.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul]
    apply T.mul_mem hp
    cases i with
    | inl j => exact ratio j
    | inr j =>
      change φ (chartOutput Y k j) ∈ T
      rw [chartOutput_specializes Y k φ hd]
      exact values (Y j)

/-- On a component of the deformed graph, the recovered parameters generate
the whole function field over the parameter field. The quotient map `π`
represents the component and its variable `X` represents the deformation
parameter. -/
theorem chart_generates_component {A E : Type*} [CommRing A] [Field E]
    [Algebra K E] [Algebra K A] [Algebra E L] [IsScalarTower K E L]
    [Algebra A L] [IsFractionRing A L] (hk : homogeneousParameters σ K k ≠ 0)
    (π : Polynomial (ChartRing Y k) →ₐ[K] A) (hπ : Function.Surjective π)
    (φ : ChartRing Y k →ₐ[K] L) (hφ : ∀ r, φ r = algebraMap A L (π (Polynomial.C r)))
    (hd : φ (chartRatio Y k none) ≠ 0)
    (ht : ∃ t : E, algebraMap A L (π Polynomial.X) = algebraMap E L t) :
    IntermediateField.adjoin E (Set.range (chartParameters Y k φ)) = ⊤ := by
  let T := IntermediateField.adjoin E (Set.range (chartParameters Y k φ))
  have hR := chart_image_in_field Y k hk φ hd (T.restrictScalars K)
    (fun i => IntermediateField.subset_adjoin E _ ⟨i, rfl⟩)
  obtain ⟨t, ht⟩ := ht
  have hA (a : A) : algebraMap A L a ∈ T := by
    obtain ⟨p, rfl⟩ := hπ a
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add]; exact T.add_mem hp hq
    | monomial n r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, ← hφ, ht]
      exact T.mul_mem (hR r) (pow_mem (T.algebraMap_mem t) n)
  apply top_unique
  intro a _
  obtain ⟨p, q, _, e⟩ := IsFractionRing.div_surjective A a
  exact e ▸ T.div_mem (hA p) (hA q)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveRealization
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- The function field of the component has a discrete place above the chosen
point of the zero fiber, with simultaneous specialization of all coordinate
functions. This combines the Jacobian separability argument and normalization
over the parameter line. -/
theorem place_at_special_point {K A L ι : Type*} [Field K] [CommRing A]
    [Field L] [Algebra K A] [Algebra A L] [IsFractionRing A L]
    [Algebra (Polynomial K) A] [Algebra (Polynomial K) L] [IsScalarTower (Polynomial K) A L]
    [Algebra (FractionRing (Polynomial K)) L]
    [IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) L]
    [Fintype ι] [DecidableEq ι] (point : A →ₐ[K] K)
    (hzero : point (algebraMap (Polynomial K) A Polynomial.X) = 0)
    (g : ι → MvPolynomial ι (FractionRing (Polynomial K))) (x : ι → L)
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial K)) (Set.range x) = ⊤)
    (hroot : ∀ i, aeval x (g i) = 0)
    (hjac : (Matrix.of fun i j => aeval x (pderiv j (g i))).det ≠ 0) :
    ∃ (V : ValuationSubring L) (regular : ∀ a : A, algebraMap A L a ∈ V),
      IsDiscreteValuationRing V ∧ algebraMap (Polynomial K) L Polynomial.X ∈ V.nonunits ∧
      ∀ a : A, IsLocalRing.residue V ⟨algebraMap A L a, regular a⟩ =
        IsLocalRing.residue V ⟨algebraMap A L (algebraMap K A (point a)), regular _⟩ := by
  obtain ⟨hfin, hsep⟩ := finite_separable_of_nonsingular_system g x hgen hroot hjac
  let inc := algebraMap A L
  have hker : RingHom.ker inc ≤ RingHom.ker point.toRingHom :=
    fun a ha => by
      have eq : a = 0 := IsFractionRing.injective A L (ha.trans (map_zero inc).symm)
      simp [eq]
  obtain ⟨V, hreg, hspec⟩ := valuationRing_of_kernel_le inc point.toRingHom hker
  have regular (a : A) : inc a ∈ V := hreg ⟨a, rfl⟩
  have h0 : algebraMap (Polynomial K) L Polynomial.X ∈ V.nonunits := by
    rw [IsScalarTower.algebraMap_apply (Polynomial K) A L]
    exact hspec _ hzero
  refine ⟨V, regular, discrete_place_over_parameter V (fun p => ?_) h0, h0, fun a => ?_⟩
  · rw [IsScalarTower.algebraMap_apply (Polynomial K) A L]
    exact regular _
  · rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    apply V.coe_mem_nonunits_iff.mp
    change inc a - inc (algebraMap K A (point a)) ∈ V.nonunits
    rw [← map_sub]
    apply hspec
    simp

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveGraphPlace
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {σ ι K : Type*} [Field K]
variable (Y : ι → MvPolynomial σ K) (k : Option σ)

/-- A point of the graph zero locus gives a character of the actual chart algebra. -/
theorem graph_point_character (z : Option σ → K) (c : ι → K)
    (h : Sum.elim z c ∈ zeroLocus K (RingHom.ker (graphChartMap Y k))) :
    ∃ point : ChartRing Y k →ₐ[K] K,
      (∀ j, point (chartRatio Y k j) = z j) ∧ (∀ i, point (chartOutput Y k i) = c i) := by
  let f := graphChartAlgHom Y k
  let e := Ideal.quotientKerEquivRange f
  let a := aeval (R := K) (Sum.elim z c)
  have vanishes : ∀ p ∈ RingHom.ker f, a p = 0 := by
    intro p hp
    apply h p
    rwa [← graphChartAlgHom_toRingHom]
  let v := (Ideal.Quotient.liftₐ (RingHom.ker f) a vanishes).comp e.symm.toAlgHom
  have ev (p : MvPolynomial (Option σ ⊕ ι) K) : v (f.rangeRestrict p) = a p := by
    have eq : e (Ideal.Quotient.mk _ p) = f.rangeRestrict p := rfl
    rw [← eq]
    change (Ideal.Quotient.liftₐ _ a vanishes) (e.symm (e _)) = _
    rw [AlgEquiv.symm_apply_apply]
    rfl
  exact ⟨v, fun j => (ev (X (.inl j))).trans (aeval_X _ _),
    fun i => (ev (X (.inr i))).trans (aeval_X _ _)⟩

/-- A component through the retained special-fiber point has the induced
character, with its parameter specializing to zero. -/
theorem special_point_on_component {S : Type*} [CommRing S] [Algebra K S]
    (v : S →ₐ[K] K) (P : Ideal (Polynomial S))
    (hP : P ≤ RingHom.ker (Polynomial.aevalTower v 0)) :
    ∃ point : ComponentRing (A := Polynomial S) P →ₐ[K] K,
      point (Ideal.Quotient.mk P Polynomial.X) = 0 ∧
        ∀ r : S, point (Ideal.Quotient.mk P (Polynomial.C r)) = v r := by
  let p := Polynomial.aevalTower v 0
  refine ⟨Ideal.Quotient.liftₐ P p (fun _ h => hP h), ?_, fun r => ?_⟩
  · exact Polynomial.aevalTower_X v 0
  · exact Polynomial.aevalTower_C v 0 r

/-- The generic parameters of a component of the deformed graph realize the
boundary values of the original output table. This conclusion allows arbitrary
poles in the individual parameters. -/
theorem chart_place_realizes_outputs {A L : Type*} [CommRing A]
    [Field L] [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L]
    [IsFractionRing A L] [Algebra (Polynomial K) A] [Algebra (Polynomial K) L]
    [IsScalarTower (Polynomial K) A L] [Algebra (FractionRing (Polynomial K)) L]
    [IsScalarTower K (FractionRing (Polynomial K)) L]
    [IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) L]
    [Fintype σ] [DecidableEq σ] (hk : homogeneousParameters σ K k ≠ 0)
    (π : Polynomial (ChartRing Y k) →ₐ[K] A) (hπ : Function.Surjective π)
    (ht : π Polynomial.X = algebraMap (Polynomial K) A Polynomial.X)
    (φ : ChartRing Y k →ₐ[K] L) (hφ : ∀ r, φ r = algebraMap A L (π (Polynomial.C r)))
    (hd : φ (chartRatio Y k none) ≠ 0) (point : A →ₐ[K] K) (c : ι → K)
    (h0 : point (π Polynomial.X) = 0)
    (houtput : ∀ i, point (π (Polynomial.C (chartOutput Y k i))) = c i)
    (g : σ → MvPolynomial σ (FractionRing (Polynomial K)))
    (hroot : ∀ i, aeval (chartParameters Y k φ) (g i) = 0)
    (hjac : (Matrix.of fun i j => aeval (chartParameters Y k φ) (pderiv j (g i))).det ≠ 0) :
    ∃ (V : ValuationSubring L), IsDiscreteValuationRing V ∧
      (∀ p : Polynomial K, algebraMap (Polynomial K) L p ∈ V) ∧
      algebraMap (Polynomial K) L Polynomial.X ∈ V.nonunits ∧
      ∀ i, aeval (chartParameters Y k φ) (Y i) ∈ V ∧
        aeval (chartParameters Y k φ) (Y i) - algebraMap K L (c i) ∈ V.nonunits := by
  have hgen := chart_generates_component Y k hk π hπ φ hφ hd
    (E := FractionRing (Polynomial K))
    ⟨algebraMap (Polynomial K) (FractionRing (Polynomial K)) Polynomial.X, by
      rw [ht, ← IsScalarTower.algebraMap_apply (Polynomial K) A L,
        ← IsScalarTower.algebraMap_apply (Polynomial K) (FractionRing (Polynomial K)) L]⟩
  obtain ⟨V, reg, hdis, hz, hres⟩ := place_at_special_point point (ht ▸ h0)
    g _ hgen hroot hjac
  have hregular (p : Polynomial K) : algebraMap (Polynomial K) L p ∈ V := by
    rw [IsScalarTower.algebraMap_apply (Polynomial K) A L]
    exact reg _
  refine ⟨V, hdis, hregular, hz, fun i => ?_⟩
  let a := π (Polynomial.C (chartOutput Y k i))
  have ey : aeval (chartParameters Y k φ) (Y i) = algebraMap A L a :=
    (chartOutput_specializes Y k φ hd i).symm.trans (hφ _)
  rw [ey]
  refine ⟨reg a, ?_⟩
  rw [← houtput i, IsScalarTower.algebraMap_apply K A L]
  have e := hres a
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff] at e
  exact V.coe_mem_nonunits_iff.mpr e

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchIncidenceCount
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open MvPolynomial BranchSpecialization

/-- The extra source coordinate forces a strict dimension deficit even after
counting all `r^h` incidence slots. -/
theorem card_slots_lt (h r d : ℕ) :
    Fintype.card ((Fin h → Fin r) × BoundedMonomial (Fin h) ((h+1)*radius h r d*d)) <
      Fintype.card (Fin (h+1) → Fin (radius h r d+1)) := by
  let k := radius h r d
  have hcard : Fintype.card (BoundedMonomial (Fin h) ((h+1)*k*d)) ≤ ((h+1)*k*d+1)^h := by
    simpa using card_boundedMonomial_le (Fin h) ((h+1)*k*d)
  have hr : r ≤ max r 1 := le_max_left ..
  have hterm : (h+1)*k*d+1 ≤ ((h+1)*d+1)*(k+1) := by nlinarith
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  change r^h * Fintype.card (BoundedMonomial (Fin h) ((h+1)*k*d)) < (k+1)^(h+1)
  calc
    _ ≤ (max r 1)^h * (((h+1)*d+1)*(k+1))^h :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hr _) (hcard.trans (Nat.pow_le_pow_left hterm _))
    _ = k * (k+1)^h := by rw [mul_pow, ← mul_assoc, ← mul_pow]; rfl
    _ < (k+1)^(h+1) := by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

/-- A linear dependence for a table of polynomials, simultaneously in all
remainder slots. The weights are scalars in the ground field. -/
theorem exists_slot_relation {K : Type*} [Field K] (h r d : ℕ)
    (table : (Fin (h+1) → Fin (radius h r d+1)) →
      (Fin h → Fin r) → MvPolynomial (Fin h) K)
    (hdeg : ∀ i j, (table i j).totalDegree ≤ (h+1)*radius h r d*d) :
    ∃ c : (Fin (h+1) → Fin (radius h r d+1)) → K, (∃ i, c i ≠ 0) ∧
      ∀ j, ∑ i, c i • table i j = 0 := by
  classical
  let b := (h+1)*radius h r d*d
  let vector (i) (j : (Fin h → Fin r) × BoundedMonomial (Fin h) b) := (table i j.1).coeff j.2.val
  have hdep : ¬ LinearIndependent K vector := by
    intro hi
    exact (card_slots_lt h r d).not_ge (by simpa only [Module.finrank_pi] using hi.fintype_card_le_finrank)
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hdep
  refine ⟨c, ⟨i₀, hi₀⟩, ?_⟩
  intro j
  apply MvPolynomial.ext
  intro a
  by_cases ha : a.degree ≤ b
  · simpa [vector, coeff_sum, coeff_smul, Finset.sum_apply] using congrFun hc (j, ⟨a, ha⟩)
  · have hzero (i) : (table i j).coeff a = 0 := by
      by_contra hne
      exact ha ((le_totalDegree (mem_support_iff.mpr hne)).trans (hdeg i j))
    simp [coeff_sum, coeff_smul, hzero]

end Branch.Incidence

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchMixtureSelection
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open MvPolynomial

variable {E K I S : Type*} [Field E] [Fintype E] [Field K] [Fintype I] [Fintype S] {h : ℕ}

/-- Choose a grid point at which all the relations retain a nonzero univariate
coefficient. The resulting coordinate-root conditions allow only finitely many
graph points in each stratum. -/
theorem finite_coordinate_strata (embed : E →+* K) (W : S → I → MvPolynomial (Fin (h+1)) K)
    (D : ℕ) (hne : ∀ r i, W r i ≠ 0) (hdeg : ∀ r i, (W r i).totalDegree ≤ D)
    (hsize : Fintype.card S * Fintype.card I * D < Fintype.card E) :
    ∃ a : Fin h → E, (⋃ r : S, {v : I → K |
      ∀ i, eval (Fin.cons (v i) (embed ∘ a)) (W r i) = 0}).Finite := by
  classical
  let U (j : S × I) := finSuccEquiv K h (W j.1 j.2)
  have hU (j) : U j ≠ 0 := (map_ne_zero_iff _ (finSuccEquiv K h).injective).mpr (hne j.1 j.2)
  let c (j : S × I) := (U j).leadingCoeff
  have hc (j) : c j ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hU j)
  have hd (j) : (c j).totalDegree ≤ D := by
    have hj := totalDegree_coeff_finSuccEquiv_add_le (W j.1 j.2) (U j).natDegree (hc j)
    exact (Nat.le_add_right _ _).trans (hj.trans (hdeg ..))
  let en := (Fintype.equivFin (S × I)).symm
  have hs : (∑ j, (c (en j)).totalDegree) < Fintype.card E := by
    apply lt_of_le_of_lt (Finset.sum_le_sum (fun j _ => hd (en j)))
    simpa [Fintype.card_prod] using hsize
  obtain ⟨a, ha⟩ := exists_constants_avoiding embed (fun j => c (en j)) (fun j => hc _) hs
  refine ⟨a, Set.finite_iUnion fun r => ?_⟩
  let Q (i : I) := Polynomial.map (eval (embed ∘ a)) (U (r,i))
  have hQ (i) : Q i ≠ 0 := by
    intro hz
    have he := congrArg (fun P : Polynomial K => P.coeff (U (r,i)).natDegree) hz
    apply ha (en.symm (r,i))
    rw [en.apply_symm_apply]
    change eval (embed ∘ a) ((U (r,i)).coeff (U (r,i)).natDegree) = 0
    simpa only [Q, Polynomial.coeff_map, Polynomial.coeff_zero] using he
  let roots (i : I) := {x : K | (Q i).IsRoot x}
  have (i : I) : Finite (roots i) := Set.finite_coe_iff.mpr <| Polynomial.finite_setOfPred_isRoot (hQ i)
  let V := {v : I → K | ∀ i, eval (Fin.cons (v i) (embed ∘ a)) (W r i) = 0}
  let f (v : V) (i : I) : roots i :=
    ⟨v.val i, by change (Q i).eval (v.val i) = 0; simpa only [eval_eq_eval_mv_eval'] using v.prop i⟩
  apply Set.finite_coe_iff.mp
  exact Finite.of_injective f (fun v w e => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i)))

omit [Fintype I] in
/-- At a point outside the base fiber, the weighted polynomial has a unique
positive top degree whenever the selected scalar tuple consists of roots.
Truncating there gives exactly the equations used by the incidence algebra. -/
theorem top_stratum_of_roots {B : ℕ} (F : Polynomial (MvPolynomial I K)) (v : I → K)
    (a : Fin h → K) (hh : 0 < h) (hF : F.natDegree ≤ B)
    (hv : F.map (eval v) ≠ 0) (hroot : ∀ j, (F.map (eval v)).eval (a j) = 0) :
    ∃ r : Fin B, eval v (F.coeff (r.val+1)) ≠ 0 ∧
      ∀ j, eval v (F.coeff (r.val+1)) * (a j)^(r.val+1) +
        ∑ i : Fin (r.val+1), eval v (F.coeff i.val) * (a j)^i.val = 0 := by
  let P := F.map (eval v)
  have hpos : P.natDegree ≠ 0 := by
    intro hz
    have h := hroot ⟨0, hh⟩
    change P.eval _ = 0 at h
    rw [Polynomial.eq_C_of_natDegree_eq_zero hz, Polynomial.eval_C] at h
    exact hv ((Polynomial.eq_C_of_natDegree_eq_zero hz).trans (by simp [h]))
  have hle : P.natDegree ≤ B := (Polynomial.natDegree_map_le ..).trans hF
  let r : Fin B := ⟨P.natDegree-1, by omega⟩
  have he : r.val+1 = P.natDegree := by dsimp [r]; omega
  refine ⟨r, ?_, fun j => ?_⟩
  · rw [he, ← Polynomial.coeff_map]
    exact Polynomial.leadingCoeff_ne_zero.mpr hv
  · have hz := hroot j
    change P.eval (a j) = 0 at hz
    rw [Polynomial.eval_eq_sum_range, ← he, Finset.sum_range_succ] at hz
    rw [← Fin.sum_univ_eq_sum_range] at hz
    simpa only [P, Polynomial.coeff_map, add_comm] using hz

end Branch.Incidence

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchIncidenceRelation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open MvPolynomial

variable {I K L : Type*} [Field K] [Field L] [Algebra K L] {h r d : ℕ}

private theorem boxDegree_injective {m k : ℕ} : Function.Injective (boxDegree (m := m) (k := k)) := by
  intro u v e
  exact funext fun i => Fin.ext (DFunLike.congr_fun e i)

/-- A graph coordinate on a root incidence stratum satisfies a nonzero
equation with the selected roots. The cutoff depends on the number of
parameters, the root degree and the chart degree. -/
theorem exists_root_relation (z : Fin h → L) (g : I → L)
    (den : MvPolynomial (Fin h) K) (num : I → MvPolynomial (Fin h) K)
    (hden : aeval z den ≠ 0) (hd : den.totalDegree ≤ d) (hn : ∀ i, (num i).totalDegree ≤ d)
    (hg : ∀ i, g i * aeval z den = aeval z (num i))
    (w G : MvPolynomial I K) (f : Fin (r+1) → MvPolynomial I K)
    (hw : w.totalDegree ≤ 1) (hG : G.totalDegree ≤ 1) (hf : ∀ i, (f i).totalDegree ≤ 1) :
    ∃ W : MvPolynomial (Fin (h+1)) K, W ≠ 0 ∧ W.totalDegree ≤ (h+1)*radius h (r+1) d ∧
      ∀ (v : I → K) (a : Fin h → K),
        (∀ p : MvPolynomial I K, aeval g p = 0 → eval v p = 0) → eval v G ≠ 0 →
        (∀ j, eval v G * (a j)^(r+1) + ∑ i, eval v (f i) * (a j)^i.val = 0) →
        eval (Fin.cons (eval v w) a) W = 0 := by
  classical
  let k := radius h (r+1) d
  let b := (h+1)*k
  let slot (u : Fin (h+1) → Fin (k+1)) (l : Fin h → Fin (r+1)) := monomialSlot w G f u l
  have hslot (u l) : (slot u l).totalDegree ≤ b := degree_monomialSlot w G f hw hG hf u l
  let table u l := clearedSubstitution den num b (slot u l)
  have htable u l : (table u l).totalDegree ≤ b*d := clearedSubstitution_degree den num hd hn _ (hslot u l)
  obtain ⟨c, ⟨u₀, hu₀⟩, hc⟩ := exists_slot_relation h (r+1) d table htable
  let W : MvPolynomial (Fin (h+1)) K := ∑ u, monomial (boxDegree u) (c u)
  have hW : W ≠ 0 := by
    intro hz
    have hc₀ := congrArg (fun p : MvPolynomial (Fin (h+1)) K => p.coeff (boxDegree u₀)) hz
    exact hu₀ (by simpa [W, coeff_sum, coeff_monomial, boxDegree_injective.eq_iff] using hc₀)
  have hWd : W.totalDegree ≤ b := by
    apply totalDegree_finsetSum_le
    intro u _
    apply (totalDegree_monomial_le ..).trans
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    have hle := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Nat.le_of_lt_succ (u i).isLt)
    simpa [boxDegree, b] using hle
  have hgraph (l : Fin h → Fin (r+1)) : aeval g (∑ u, c u • slot u l) = 0 := by
    have h := congrArg (aeval z) (hc l)
    have hmap (u) : aeval z (table u l) = aeval g (slot u l) * (aeval z den)^b :=
      eval_clearedSubstitution z g den num hg _ (hslot u l)
    have he : aeval z (∑ u, c u • table u l) =
        aeval g (∑ u, c u • slot u l) * (aeval z den)^b := by
      simp only [map_sum, map_smul, hmap, Finset.sum_mul, smul_mul_assoc]
    rw [he, map_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hden)
  refine ⟨W, hW, hWd, ?_⟩
  intro v a hv hunit hroots
  have hzero (l : Fin h → Fin (r+1)) : ∑ u, c u * eval v (slot u l) = 0 := by
    simpa [map_sum, smul_eq_C_mul] using hv _ (hgraph l)
  let point : Fin (h+1) → K := Fin.cons (eval v w) a
  have hWval : eval point W = ∑ u, c u * ∏ j, point j ^ (u j).val := by
    simp only [W, map_sum, eval_monomial]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finsupp.prod_fintype _ _ (fun j => pow_zero (point j))]
    rfl
  have hrow (u : Fin (h+1) → Fin (k+1)) :
      eval v G^(h*k) * (∏ j, point j^(u j).val) =
        ∑ l : Fin h → Fin (r+1), eval v (slot u l) * ∏ i, (a i)^(l i).val := by
    simp only [slot, map_monomialSlot]
    exact (sum_monomialSlot (eval v w) (eval v G) (eval v ∘ f) u a hroots).symm
  apply (mul_eq_zero.mp (show (eval v G)^(h*k) * eval point W = 0 from ?_)).resolve_left (pow_ne_zero _ hunit)
  rw [hWval, Finset.mul_sum]
  calc
    _ = ∑ u, c u * (eval v G^(h*k) * ∏ j, point j^(u j).val) := by
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ l : Fin h → Fin (r+1), (∑ u, c u * eval v (slot u l)) * ∏ i, (a i)^(l i).val := by
      simp only [hrow, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
      exact Finset.sum_comm
    _ = 0 := by simp only [hzero, zero_mul, Finset.sum_const_zero]

end Branch.Incidence

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DecisionDeformationFractionField
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Decision

open scoped nonZeroDivisors

variable (E : Type*) {A : Type*} [Field E] [CommRing A] [IsDomain A] [Algebra E A]

/-- The rational-function embedding extends polynomial evaluation. -/
theorem parameterFractionMap_polynomial (t : A) (ht : Function.Injective (Polynomial.aeval (R := E) t))
    (p : Polynomial E) :
    parameterFractionMap E t ht (algebraMap _ (FractionRing (Polynomial E)) p) =
      parameterPolynomialMap E t p :=
  IsFractionRing.lift_algebraMap _ _

end Decision

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveComponentField
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Decision

/-- The scalar towers on the component and its fraction field, including the
identity of the deformation parameter in the component ring. -/
theorem component_scalar_towers (K : Type*) {A : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] (a : A) (ha : Function.Injective (Polynomial.aeval (R := K) a)) :
    letI := (Polynomial.aeval (R := K) a).toRingHom.toAlgebra
    letI := (parameterFractionMap K a ha).toAlgebra
    IsScalarTower (Polynomial K) A (FractionRing A) ∧
      IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) (FractionRing A) ∧
      IsScalarTower K (FractionRing (Polynomial K)) (FractionRing A) ∧
      IsScalarTower K (Polynomial K) A ∧ a = algebraMap (Polynomial K) A Polynomial.X := by
  let := (Polynomial.aeval (R := K) a).toRingHom.toAlgebra
  let := (parameterFractionMap K a ha).toAlgebra
  have hA : IsScalarTower (Polynomial K) A (FractionRing A) := inferInstance
  have hT : IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) (FractionRing A) :=
    .of_algebraMap_eq fun p => (parameterFractionMap_polynomial K a ha p).symm
  have hKA : IsScalarTower K (Polynomial K) A := .of_algebraMap_eq fun z => (Polynomial.aeval_C a z).symm
  have : IsScalarTower K (Polynomial K) (FractionRing A) :=
    IsScalarTower.to₁₂₄ K (Polynomial K) A (FractionRing A)
  exact ⟨hA, hT, IsScalarTower.to₁₃₄ K (Polynomial K) _ _, hKA, (Polynomial.aeval_X a).symm⟩

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCone
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- Homogenization recovers the equation on the affine chart over any extension field. -/
theorem eval_coneEquation {ι K L : Type*} [Field K] [Field L] (f : K →+* L)
    (p : MvPolynomial ι K) (a : L) (b : ι → L) (ha : a ≠ 0) :
    eval₂ f (fun j : Option ι => j.elim a b) (coneEquation p) =
      a ^ p.totalDegree * eval₂ f (fun i => b i / a) p := by
  classical
  conv_rhs => rhs; rw [p.as_sum]
  simp only [coneEquation, eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X, eval₂_rename,
    eval₂_monomial, Function.comp_apply, Option.elim, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Finsupp.prod, Finsupp.sum, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  have hm' := le_totalDegree hm
  change ∑ i ∈ m.support, m i ≤ p.totalDegree at hm'
  rw [← Nat.sub_add_cancel hm', pow_add]
  field_simp
  rw [Nat.add_sub_cancel]
  ring

/-- Scaling every homogeneous coordinate scales the value by the power of the
total degree, including at scale zero. -/
theorem eval_coneEquation_scale {ι K L : Type*} [Field K] [CommRing L] (f : K →+* L)
    (p : MvPolynomial ι K) (t : L) (x : Option ι → L) :
    eval₂ f (fun j => t * x j) (coneEquation p) =
      t ^ p.totalDegree * eval₂ f x (coneEquation p) := by
  classical
  simp only [coneEquation, eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X, eval₂_rename,
    eval₂_monomial, Function.comp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hm' := le_totalDegree hm
  change ∑ i ∈ m.support, m i ≤ p.totalDegree at hm'
  have e := congrArg (t ^ ·) (Nat.sub_add_cancel hm')
  rw [pow_add] at e
  rw [← e]
  ring

/-- Substituting polynomials of degree at most one cannot increase total degree. -/
theorem totalDegree_affine_substitution {ι κ K : Type*} [Field K]
    (p : MvPolynomial ι K) (u : ι → MvPolynomial κ K) (hu : ∀ i, (u i).totalDegree ≤ 1) :
    (aeval u p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => arg 1; rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd ..).trans ?_
  refine (Finset.sum_le_sum (fun i (_ : i ∈ m.support) => (totalDegree_pow ..).trans
    ((Nat.mul_le_mul_left (m i) (hu i)).trans_eq (Nat.mul_one _)))).trans ?_
  exact le_totalDegree hm

/-- The cone chart has only one more parameter and its coordinate degrees rise by at most one. -/
theorem coneTable_degree {ι K : Type*} [Field K] {h d : ℕ} (b : MvPolynomial (Fin h) K)
    (a : ι → MvPolynomial (Fin h) K) (hb : b.totalDegree ≤ d) (ha : ∀ i, (a i).totalDegree ≤ d)
    (i : Option ι) : (coneTable b a i).totalDegree ≤ d + 1 := by
  have hi : (i.elim b a).totalDegree ≤ d := by cases i <;> simp [*, Option.elim]
  exact (totalDegree_mul ..).trans (by
    rw [totalDegree_X]; have := (totalDegree_rename_le Fin.succ _).trans hi; omega)

/-- Substitution into the cone table followed by evaluation at `(s,x)` evaluates the
homogeneous output variables at their indicated values. -/
theorem eval_coneTable {ι K L : Type*} [Field K] [Field L] {h : ℕ} (f : K →+* L)
    (b : MvPolynomial (Fin h) K) (a : ι → MvPolynomial (Fin h) K)
    (p : MvPolynomial (Option ι) K) (s : L) (x : Fin h → L) :
    eval₂ f (Fin.cons s x) (aeval (coneTable b a) p) =
      eval₂ f (fun j => s * eval₂ f x (j.elim b a)) p := by
  have hom : (eval₂Hom f (Fin.cons s x)).comp (aeval (coneTable b a)).toRingHom =
      eval₂Hom f (fun j => s * eval₂ f x (j.elim b a)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [RingHom.comp_apply]
    · intro j
      simp [RingHom.comp_apply, coneTable, eval₂_rename]
  exact RingHom.congr_fun hom p

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchRationalDegree
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {K ι : Type*} [Field K] [Infinite K] [Fintype ι] {h : ℕ}

omit [Infinite K] in
private theorem eval_generic (b : MvPolynomial (Fin h) K) :
    eval₂ (algebraMap K (ParameterField (Fin h) K))
      (fun j => algebraMap _ _ (X j : MvPolynomial (Fin h) K)) b = algebraMap _ _ b := by
  let inc := algebraMap (MvPolynomial (Fin h) K) (ParameterField (Fin h) K)
  change eval₂Hom _ (fun j => inc (X j)) b = inc b
  exact RingHom.congr_fun (MvPolynomial.ringHom_ext
    (fun r => by simp [inc, IsScalarTower.algebraMap_apply K (MvPolynomial (Fin h) K) (ParameterField (Fin h) K)])
    (fun j => by simp)) b

omit [Fintype ι] in
private theorem cone_zero_of_relation (b : MvPolynomial (Fin h) K)
    (a : ι → MvPolynomial (Fin h) K) (hb : b ≠ 0) (p : MvPolynomial ι K)
    (hp : aeval (fun i => algebraMap _ (ParameterField (Fin h) K) (a i) /
      algebraMap _ _ b) p = 0) :
    aeval (coneTable b a) (coneEquation p) = 0 := by
  let L := ParameterField (Fin h) K
  let inc := algebraMap (MvPolynomial (Fin h) K) L
  have hi : Function.Injective inc := IsFractionRing.injective _ _
  have hscalar : inc.comp C = algebraMap K L := by
    ext k; exact (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin h) K) L k).symm
  have hden : inc b ≠ 0 := (map_ne_zero_iff inc hi).mpr hb
  have hbase : aeval (fun j : Option ι => j.elim b a) (coneEquation p) = 0 := by
    apply hi
    rw [map_zero, MvPolynomial.map_aeval]
    change eval₂Hom (inc.comp C) (fun i => inc (i.elim b a)) (coneEquation p) = 0
    have hc (j : Option ι) : inc (j.elim b a) = j.elim (inc b) (inc ∘ a) := by cases j <;> rfl
    simp_rw [hc]
    rw [hscalar, coe_eval₂Hom, eval_coneEquation _ _ _ _ hden]
    change inc b ^ p.totalDegree * aeval (fun i => inc (a i) / inc b) p = 0
    rw [hp, mul_zero]
  apply MvPolynomial.funext
  intro y
  let s := y 0
  let x := fun j : Fin h => y j.succ
  have hy : y = Fin.cons s x := (Fin.cons_self_tail y).symm
  change eval₂ (RingHom.id K) y _ = _
  rw [hy, eval_coneTable]
  have hsc := eval_coneEquation_scale (RingHom.id K) p s
    (fun j : Option ι => eval₂ (RingHom.id K) x (j.elim b a))
  rw [hsc]
  have hx := congrArg (eval x) hbase
  rw [map_zero, MvPolynomial.map_aeval] at hx
  have hid : (eval x).comp (algebraMap K (MvPolynomial (Fin h) K)) = RingHom.id K := by
    ext k; simp
  rw [hid] at hx
  change eval₂ (RingHom.id K) (fun i => eval₂ (RingHom.id K) x (i.elim b a)) (coneEquation p) = 0 at hx
  rw [hx, mul_zero, map_zero]

/-- Effective separation of a rational image from a point, over an arbitrary infinite
field. The input relation may have arbitrary degree. -/
theorem bounded_rational_separator (b : MvPolynomial (Fin h) K)
    (a : ι → MvPolynomial (Fin h) K) (c : ι → K) {d : ℕ} (hb : b ≠ 0)
    (hbd : b.totalDegree ≤ d) (had : ∀ i, (a i).totalDegree ≤ d)
    (p : MvPolynomial ι K)
    (hp : aeval (fun i => algebraMap _ (ParameterField (Fin h) K) (a i) /
      algebraMap _ _ b) p = 0) (hc : eval c p ≠ 0) :
    ∃ Q : MvPolynomial ι K, Q.totalDegree ≤ 2 * perronSimplexBound (h+2) (d+2) ∧
      aeval (fun i => algebraMap _ (ParameterField (Fin h) K) (a i) / algebraMap _ _ b) Q = 0 ∧
      eval c Q = 1 := by
  classical
  let L := ParameterField (Fin h) K
  let inc := algebraMap (MvPolynomial (Fin h) K) L
  have hden : inc b ≠ 0 := (map_ne_zero_iff inc (IsFractionRing.injective _ _)).mpr hb
  have he : eval (fun j : Option ι => j.elim 1 c) (coneEquation p) ≠ 0 := by
    change eval₂ (RingHom.id K) _ _ ≠ 0
    rw [eval_coneEquation _ _ _ _ one_ne_zero]
    simpa using hc
  obtain ⟨U, hU, hu, hpoint⟩ := bounded_separating_relation (coneTable b a)
    (fun j : Option ι => j.elim 1 c) (coneTable_degree b a hbd had) (coneEquation p)
    (cone_zero_of_relation b a hb p hp) he
  let u : Option ι → MvPolynomial ι K := fun j => j.elim 1 X
  refine ⟨aeval u U, (totalDegree_affine_substitution U u (fun j => by cases j <;> simp [u])).trans hU, ?_, ?_⟩
  · let rr (i : ι) := inc (a i) / inc b
    let x := fun j : Fin h => inc (X j)
    have hz := congrArg (eval₂Hom (algebraMap K L) (Fin.cons (inc b)⁻¹ x)) hu
    change eval₂ (algebraMap K L) _ (aeval (coneTable b a) U) = _ at hz
    rw [eval_coneTable, map_zero] at hz
    simp_rw [show ∀ f : MvPolynomial (Fin h) K, eval₂ (algebraMap K L) x f = inc f from eval_generic] at hz
    change aeval rr (aeval u U) = 0
    rw [← AlgHom.comp_apply, comp_aeval]
    change eval₂ (algebraMap K L) _ U = 0
    convert hz using 2 <;> try rfl
    funext j
    cases j with
    | none => simpa only [Option.elim, u, map_one] using (inv_mul_cancel₀ hden).symm
    | some i => simp [u, rr, div_eq_mul_inv, mul_comm]
  · rw [MvPolynomial.map_aeval]
    have e : (eval c).comp (algebraMap K (MvPolynomial ι K)) = RingHom.id K := by ext k; simp
    rw [e]
    have hs : (fun i => eval c (u i)) = fun j : Option ι => j.elim 1 c := by
      funext j; cases j <;> simp [u]
    rw [hs]
    exact hpoint

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveArithmeticPlace
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

/-- The residue field of a centered place of a finite separable function field
over a finite constant field is finite. -/
theorem finite_residue_over_parameter {K L : Type*} [Field K] [Finite K] [Field L]
    [Algebra (Polynomial K) L] [Algebra (FractionRing (Polynomial K)) L]
    [IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) L]
    [FiniteDimensional (FractionRing (Polynomial K)) L]
    [Algebra.IsSeparable (FractionRing (Polynomial K)) L]
    (V : ValuationSubring L) (hregular : ∀ a : Polynomial K, algebraMap _ L a ∈ V)
    (hzero : algebraMap (Polynomial K) L Polynomial.X ∈ V.nonunits) :
    Finite (IsLocalRing.ResidueField V) := by
  let B := lineNormalization K L
  obtain ⟨P, hP, hne, heq⟩ := exists_normalized_center V hregular hzero
  have : IsDedekindDomain B := inferInstanceAs (IsDedekindDomain (integralClosure (Polynomial K) L))
  have : P.IsMaximal := hP.isMaximal hne
  let : Field (B ⧸ P) := Ideal.Quotient.field P
  let : Algebra (Polynomial K) B := inferInstanceAs (Algebra (Polynomial K)
    (integralClosure (Polynomial K) L))
  let j : Polynomial K →+* B := algebraMap _ (integralClosure (Polynomial K) L)
  have hj : j.Finite := by
    have : IsNoetherian (Polynomial K) (integralClosure (Polynomial K) L) :=
      IsIntegralClosure.isNoetherian (Polynomial K) (FractionRing (Polynomial K)) L _
    exact RingHom.finite_algebraMap.mpr (inferInstanceAs (Module.Finite (Polynomial K)
      (integralClosure (Polynomial K) L)))
  let f := (Ideal.Quotient.mk P).comp (j.comp Polynomial.C)
  have hf : f.FiniteType := (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective).comp
    (hj.finiteType.comp (RingHom.finiteType_algebraMap.mpr (inferInstanceAs
      (Algebra.FiniteType K (Polynomial K)))))
  let : Algebra K (B ⧸ P) := f.toAlgebra
  have : Module.Finite K (B ⧸ P) := RingHom.finite_iff_finiteType_of_isJacobsonRing.mpr hf
  have : Finite (B ⧸ P) := Module.finite_of_finite K
  let e : Localization.AtPrime P ≃+* V := (LocalSubring.ofPrimeEquiv B P).toRingEquiv.trans
    (RingEquiv.subringCongr heq)
  let r := IsLocalRing.ResidueField.mapEquiv e
  have : Finite (IsLocalRing.ResidueField (Localization.AtPrime P)) := inferInstanceAs (Finite P.ResidueField)
  exact Finite.of_surjective r r.surjective

/-- Restricting the geometric place along a field embedding preserves vanishing
in the residue field as well as regularity. -/
theorem vanishes_at_comap {L Ω : Type*} [Field L] [Field Ω] (V : ValuationSubring Ω)
    (f : L →+* Ω) (z : L) : z ∈ (V.comap f).nonunits ↔ f z ∈ V.nonunits := by
  rw [(V.comap f).mem_nonunits_iff_or, V.mem_nonunits_iff_or, map_eq_zero,
    ValuationSubring.mem_comap, map_inv₀]

/-- On the arithmetic function field generated by the root coordinates the
restricted geometric place supplies precisely a discrete ring with finite
residue field and the same output residues. -/
theorem arithmetic_place_of_nonsingular_root {E L Ω ι : Type*} [Field E] [Finite E]
    [Field L] [Field Ω] [Algebra (Polynomial E) L] [Algebra (FractionRing (Polynomial E)) L]
    [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) L] [Fintype ι] [DecidableEq ι]
    (g : ι → MvPolynomial ι (FractionRing (Polynomial E))) (x : ι → L)
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (hroot : ∀ i, MvPolynomial.aeval x (g i) = 0)
    (hjac : (Matrix.of fun i j => MvPolynomial.aeval x (MvPolynomial.pderiv j (g i))).det ≠ 0)
    (V : ValuationSubring Ω) (f : L →+* Ω)
    (hreg : ∀ a : Polynomial E, f (algebraMap _ L a) ∈ V)
    (h0 : f (algebraMap (Polynomial E) L Polynomial.X) ∈ V.nonunits) :
    IsDiscreteValuationRing (V.comap f) ∧ Finite (IsLocalRing.ResidueField (V.comap f)) := by
  obtain ⟨_, _⟩ := finite_separable_of_nonsingular_system g x hgen hroot hjac
  have ht := (vanishes_at_comap V f _).mpr h0
  exact ⟨discrete_place_over_parameter (V.comap f) hreg ht,
    finite_residue_over_parameter (V.comap f) hreg ht⟩

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveArithmeticDescent
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- The coordinates and their equations descend to their generated intermediate
field, keeping the full Jacobian determinant. -/
theorem root_on_generated_field {F Ω σ : Type*} [Field F] [Field Ω] [Algebra F Ω]
    [Fintype σ] [DecidableEq σ] (g : σ → MvPolynomial σ F) (x : σ → Ω)
    (hz : ∀ i, aeval x (g i) = 0)
    (hJ : (Matrix.of fun i j => aeval x (pderiv j (g i))).det ≠ 0) :
    let S := IntermediateField.adjoin F (Set.range x)
    ∃ xs : σ → S, S.val ∘ xs = x ∧ IntermediateField.adjoin F (Set.range xs) = ⊤ ∧
      (∀ i, aeval xs (g i) = 0) ∧
      (Matrix.of fun i j => aeval xs (pderiv j (g i))).det ≠ 0 := by
  let S := IntermediateField.adjoin F (Set.range x)
  let xs : σ → S := fun i => ⟨x i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
  have ev (p : MvPolynomial σ F) : S.val (aeval xs p) = aeval x p := comp_aeval_apply _ _ _
  refine ⟨xs, rfl, ?_, fun i => S.val.injective ((ev (g i)).trans ((hz i).trans (map_zero S.val).symm)), ?_⟩
  · apply IntermediateField.map_injective S.val
    rw [IntermediateField.adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
    rfl
  · intro h
    apply hJ
    let J := Matrix.of fun i j => aeval xs (pderiv j (g i))
    have he : J.map S.val = Matrix.of fun i j => aeval x (pderiv j (g i)) := by
      ext i j
      exact ev _
    rw [← he]
    exact (S.val.map_det J).symm.trans ((congrArg S.val h).trans (map_zero S.val))

/-- The actual restricted arithmetic valuation in §10.1. The `E(t)`-coordinates
are generated by `x`; each polynomial table output over the advice field
retains its prescribed regular residue. -/
theorem restricted_branch_over_finite_field {E Ω σ ι : Type*} [Field E] [Finite E] [Field Ω]
    [Algebra (FractionRing (Polynomial E)) Ω] [Fintype σ] [DecidableEq σ]
    (g : σ → MvPolynomial σ (FractionRing (Polynomial E))) (x : σ → Ω)
    (hroot : ∀ i, aeval x (g i) = 0)
    (hjac : (Matrix.of fun i j => aeval x (pderiv j (g i))).det ≠ 0)
    (V : ValuationSubring Ω)
    (hreg : ∀ a : Polynomial E, algebraMap (FractionRing (Polynomial E)) Ω
      (algebraMap _ _ a) ∈ V)
    (h0 : algebraMap (FractionRing (Polynomial E)) Ω
      (algebraMap (Polynomial E) _ Polynomial.X) ∈ V.nonunits)
    (Y : ι → MvPolynomial σ (FractionRing (Polynomial E))) (c : ι → FractionRing (Polynomial E))
    (hc : ∀ i, aeval x (Y i) ∈ V ∧ aeval x (Y i) - algebraMap _ Ω (c i) ∈ V.nonunits) :
    let F := FractionRing (Polynomial E)
    let S := IntermediateField.adjoin F (Set.range x)
    let W := V.comap S.val.toRingHom
    ∃ xs : σ → S, S.val ∘ xs = x ∧ IntermediateField.adjoin F (Set.range xs) = ⊤ ∧
      FiniteDimensional F S ∧ Algebra.IsSeparable F S ∧ IsDiscreteValuationRing W ∧
      Finite (IsLocalRing.ResidueField W) ∧ ∀ i, aeval xs (Y i) ∈ W ∧
        aeval xs (Y i) - algebraMap F S (c i) ∈ W.nonunits := by
  let F := FractionRing (Polynomial E)
  let S := IntermediateField.adjoin F (Set.range x)
  let W := V.comap S.val.toRingHom
  let : Algebra (Polynomial E) S :=
    ((algebraMap F S).comp (algebraMap (Polynomial E) F)).toAlgebra
  have : IsScalarTower (Polynomial E) F S := .of_algebraMap_eq fun _ => rfl
  obtain ⟨xs, hxs, hgen, hrootS, hJS⟩ := root_on_generated_field g x hroot hjac
  obtain ⟨hfin, hsep⟩ := finite_separable_of_nonsingular_system g xs hgen hrootS hJS
  obtain ⟨hdvr, hκ⟩ := arithmetic_place_of_nonsingular_root g xs hgen hrootS hJS
    V S.val.toRingHom hreg h0
  refine ⟨xs, hxs, hgen, hfin, hsep, hdvr, hκ, fun i => ?_⟩
  have ev : S.val (aeval xs (Y i)) = aeval x (Y i) := by
    rw [comp_aeval_apply]
    exact congrArg (fun w => aeval w (Y i)) hxs
  constructor
  · exact ValuationSubring.mem_comap.mpr (ev ▸ (hc i).1)
  · apply (vanishes_at_comap V S.val.toRingHom _).mpr
    change S.val (aeval xs (Y i) - algebraMap F S (c i)) ∈ V.nonunits
    rw [map_sub, ev, AlgHom.commutes]
    exact (hc i).2

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchRelationsBaseChange
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {K T L I : Type*} [Field K] [Field T] [Field L] [Algebra K T] [Algebra T L]
  [Algebra K L] [IsScalarTower K T L] {m : ℕ}

set_option maxHeartbeats 800000 in
/-- A polynomial over an extension is a finite combination of polynomials over its base
with linearly independent coefficient multipliers. -/
theorem decompose_extension_polynomial (p : MvPolynomial I T) :
    ∃ (n : ℕ) (b : Fin n → T) (P : Fin n → MvPolynomial I K),
      LinearIndependent K b ∧ p = ∑ i, C (b i) * map (algebraMap K T) (P i) := by
  classical
  let c (a : p.support) := p.coeff a.val
  let S := Submodule.span K (Set.range c)
  have : Module.Finite K S := Module.Finite.span_of_finite K (Set.finite_range c)
  let B := Module.finBasis K S
  let v (a : p.support) : S := ⟨c a, Submodule.subset_span ⟨a, rfl⟩⟩
  let r (a : p.support) (i : Fin (Module.finrank K S)) := B.repr (v a) i
  let b (i : Fin (Module.finrank K S)) := S.subtype (B i)
  let P (i : Fin (Module.finrank K S)) := ∑ a : p.support, monomial a.val (r a i)
  have hb : LinearIndependent K b := B.linearIndependent.map' S.subtype (Submodule.ker_subtype _)
  have hcoeff (a : p.support) : ∑ i, b i * algebraMap K T (r a i) = c a := by
    have h := congrArg S.subtype (B.sum_repr (v a))
    have hv : S.subtype (v a) = c a := rfl
    rw [hv] at h
    calc
      _ = ∑ i, r a i • b i := Finset.sum_congr rfl fun i _ => by
        rw [Algebra.smul_def, mul_comm]
      _ = c a := by simpa only [r, b, map_sum, map_smul] using h
  refine ⟨_, b, P, hb, ?_⟩
  simp only [P, map_sum, Finset.mul_sum, map_monomial, C_mul_monomial]
  rw [Finset.sum_comm]
  simp_rw [← map_sum, hcoeff]
  exact p.as_sum.trans (Finset.sum_coe_sort _ _).symm

/-- Equations over the extension field holding on all base points also hold at
any extension-valued point satisfying the base-field vanishing ideal. -/
theorem extend_ground_relations (S : Set (I → K)) (z : I → L)
    (hz : ∀ q : MvPolynomial I K, (∀ x ∈ S, eval x q = 0) → aeval z q = 0)
    (p : MvPolynomial I T) (hp : ∀ x ∈ S, eval (algebraMap K T ∘ x) p = 0) : aeval z p = 0 := by
  obtain ⟨n, b, P, hb, rfl⟩ := decompose_extension_polynomial (K := K) p
  have he (x) (hx : x ∈ S) : ∀ i, eval x (P i) = 0 := by
    apply Fintype.linearIndependent_iff.mp hb
    have h := hp x hx
    simpa only [map_sum, map_mul, eval_C, ← map_eval, Algebra.smul_def, mul_comm] using h
  have map_eval' (q : MvPolynomial I K) : aeval z (map (algebraMap K T) q) = aeval z q := by
    rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq K T L]
    rfl
  simp only [map_sum, map_mul, map_eval', hz _ (fun x hx => he x hx _), mul_zero, Finset.sum_const_zero]

/-- Formal vanishing on the generic rational chart is equivalent to vanishing at
all base-field affine parameters off the common denominator. -/
theorem generic_rational_relation_iff [Infinite K] (den : MvPolynomial (Fin m) K)
    (num : I → MvPolynomial (Fin m) K) (hd : den ≠ 0) (p : MvPolynomial I K) :
    aeval (fun i => algebraMap _ (ParameterField (Fin m) K) (num i) / algebraMap _ _ den) p = 0 ↔
      ∀ z : Fin m → K, eval z den ≠ 0 → eval (fun i => eval z (num i) / eval z den) p = 0 := by
  refine ⟨specialize_rational_relation den num hd p, fun h => ?_⟩
  let F := clearedSubstitution den num p.totalDegree p
  have hF : F * den = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_mul, map_zero]
    by_cases he : eval z den = 0
    · rw [he, mul_zero]
    · have hs := eval_clearedSubstitution z (fun i => eval z (num i) / eval z den) den num
          (fun i => div_mul_cancel₀ _ he) p le_rfl
      change eval z F = eval _ p * _ at hs
      rw [hs, h z he, zero_mul, zero_mul]
  have hzero := (mul_eq_zero.mp hF).resolve_right hd
  let inc := algebraMap (MvPolynomial (Fin m) K) (ParameterField (Fin m) K)
  have hd' : inc den ≠ 0 := (map_ne_zero_iff inc (IsFractionRing.injective _ _)).mpr hd
  have h := eval_clearedSubstitution (affineParameter m K) (fun i => inc (num i) / inc den) den num
    (fun i => by rw [eval_affineParameter, eval_affineParameter]; exact div_mul_cancel₀ _ hd') p le_rfl
  change aeval _ F = _ at h
  rw [hzero, map_zero, eval_affineParameter] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (pow_ne_zero _ hd')

/-- An extension-field equation for a rational chart vanishes on a point satisfying
every base-field equation of the same chart. -/
theorem rational_kernel_baseChange [Infinite K] (den : MvPolynomial (Fin m) K)
    (num : I → MvPolynomial (Fin m) K) (hd : den ≠ 0) (z : I → L)
    (hz : ∀ q : MvPolynomial I K, aeval (fun i => algebraMap _ (ParameterField (Fin m) K) (num i) /
      algebraMap _ _ den) q = 0 → aeval z q = 0) (p : MvPolynomial I T)
    (hp : aeval (fun i => algebraMap _ (ParameterField (Fin m) T) (map (algebraMap K T) (num i)) /
      algebraMap _ _ (map (algebraMap K T) den)) p = 0) : aeval z p = 0 := by
  let S := {y : I → K | ∃ x : Fin m → K, eval x den ≠ 0 ∧ y = fun i => eval x (num i) / eval x den}
  apply extend_ground_relations S z
  · intro q hq
    apply hz q
    apply (generic_rational_relation_iff den num hd q).mpr
    intro x hx
    exact hq _ ⟨x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    let inc := algebraMap K T
    have hn := (map_ne_zero_iff (map inc) (map_injective _ inc.injective)).mpr hd
    have hx' : eval (inc ∘ x) (map inc den) ≠ 0 := by
      rw [← map_eval]
      exact (map_ne_zero_iff inc inc.injective).mpr hx
    have h := specialize_rational_relation (map inc den) (fun i => map inc (num i)) hn p hp (inc ∘ x) hx'
    have e : (fun i => eval (inc ∘ x) (map inc (num i)) / eval (inc ∘ x) (map inc den)) =
        inc ∘ (fun i => eval x (num i) / eval x den) := by
      funext i
      rw [← map_eval, ← map_eval, ← map_div₀]
      rfl
    rw [e] at h
    exact h

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchTargetBaseChange
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I K T L : Type*} [Field K] [Field T] [Field L] [Algebra K T] [Algebra K L]
  [Algebra T L] [IsScalarTower K T L] {m : ℕ}

private theorem generic_graph_eq (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (p : MvPolynomial (Option (Fin m) ⊕ I) K) :
    graphChartMap Y k p = aeval (fun i => algebraMap _ (ParameterField (Fin m) K) (graphNums Y k i) /
      algebraMap _ _ (paramHomogeneous (K := K) k)) p := by
  let inc := algebraMap (MvPolynomial (Fin m) K) (ParameterField (Fin m) K)
  have eq (j : Option (Fin m)) : inc (paramHomogeneous j) = homogeneousParameters (Fin m) K j := by
    cases j <;> simp [paramHomogeneous, homogeneousParameters, inc]
  have hn : inc (paramHomogeneous k) ≠ 0 := by
    apply (map_ne_zero_iff inc (IsFractionRing.injective _ _)).mpr
    cases k <;> simp [paramHomogeneous]
  rw [← graphChartAlgHom_toRingHom]
  change aeval (graphValues Y k) p = _
  congr 2
  funext j
  cases j with
  | inl j => exact (congrArg₂ (· / ·) (eq j) (eq k)).symm
  | inr i =>
    change inc (eval₂Hom C Y (X i)) = inc (Y i * paramHomogeneous k) / inc (paramHomogeneous k)
    rw [eval₂Hom_X', map_mul, mul_div_cancel_right₀ _ hn]

/-- A point over any common extension satisfying the base graph equations satisfies
the graph equations after extension of constants. -/
theorem graphChart_kernel_baseChange [Infinite K] (Y : I → MvPolynomial (Fin m) K)
    (k : Option (Fin m)) (z : Option (Fin m) ⊕ I → L)
    (hz : RingHom.ker (graphChartMap Y k) ≤ RingHom.ker (aeval (R := K) z).toRingHom) :
    RingHom.ker (graphChartMap (fun i => map (algebraMap K T) (Y i)) k) ≤
      RingHom.ker (aeval (R := T) z).toRingHom := by
  intro p hp
  let inc := algebraMap K T
  have hd (j : Option (Fin m)) : map inc (paramHomogeneous j) = paramHomogeneous j := by
    cases j <;> simp [paramHomogeneous]
  have hn (j) : graphNums (fun i => map inc (Y i)) k j = map inc (graphNums Y k j) := by
    cases j <;> simp [graphNums, hd]
  refine rational_kernel_baseChange (paramHomogeneous k) (graphNums Y k)
    (by cases k <;> simp [paramHomogeneous]) z ?_ p ?_
  · intro q hq
    apply hz
    change graphChartMap Y k q = 0
    rwa [generic_graph_eq]
  · change graphChartMap (fun i => map inc (Y i)) k p = 0 at hp
    rw [generic_graph_eq] at hp
    simp_rw [hn] at hp
    rw [hd]
    exact hp

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchAffineJacobian
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial
open scoped Matrix

variable {K T L : Type*} [Field K] [Field T] [Field L] [Algebra K T] [Algebra T L] {m : ℕ}

/-- The chart numerator and denominator degrees in the affine parameters. -/
theorem affineChart_degrees (k : Option (Fin m)) :
    (affineChartDen (K := K) k).totalDegree ≤ 1 ∧
      ∀ j, (affineChartNum (K := K) k j).totalDegree ≤ 1 := by
  constructor
  · cases k <;> simp [affineChartDen]
  · intro j
    rcases h : chartIndex k j with _ | i <;> simp [affineChartNum, h]

omit [Algebra K T] in
private theorem generic_two_matrix (inc : K →+* T) (lift : Polynomial K →+* T)
    (hi : Function.Injective lift) (hc : ∀ k, lift (Polynomial.C k) = inc k)
    (A B : Matrix (Fin m) (Fin m) K) (hB : B.det ≠ 0) :
    (inc.mapMatrix A + (lift Polynomial.X) • inc.mapMatrix B).det ≠ 0 := by
  let t := lift Polynomial.X
  have hfactor : inc.mapMatrix A + t • inc.mapMatrix B =
      (Matrix.scalar (Fin m) t + inc.mapMatrix (A*B⁻¹)) * inc.mapMatrix B := by
    rw [add_mul, ← map_mul, B.nonsing_inv_mul_cancel_right _ (isUnit_iff_ne_zero.mpr hB), add_comm]
    congr 1
    rw [Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]
  rw [hfactor, Matrix.det_mul, ← RingHom.map_det]
  exact mul_ne_zero (determinant_generic_scalar inc lift hi hc _) ((map_ne_zero_iff inc inc.injective).mpr hB)

private theorem chart_jacobian_at_axis (k : Option (Fin m)) :
    let z : Fin m → K := fun i => if k = some i then 1 else 0
    (eval z).mapMatrix (jacobianNumerator 0 (affineChartDen k) (affineChartNum k)) =
      Matrix.diagonal (fun i => if k = some i then (-1 : K) else 1) := by
  intro z
  ext i j
  cases k with
  | none =>
    by_cases h : i = j <;> simp [jacobianNumerator, affineChartDen, affineChartNum, chartIndex,
      Matrix.scalar, Matrix.diagonal, Pi.single_apply, h]
  | some k =>
    by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hij : i = j <;>
      simp_all [jacobianNumerator, affineChartDen, affineChartNum, chartIndex,
        Matrix.scalar, Matrix.diagonal, Pi.single_apply, z, eq_comm]

private theorem affine_displacement_pencil (k : Option (Fin m)) (t : T) (z : Fin m → K)
    (A : Fin m → MvPolynomial (Fin m) K) :
    let inc := algebraMap K T
    (eval (inc ∘ z)).mapMatrix (jacobianNumerator 0 (affineChartDen k)
      (fun i => map inc (A i) + C t * affineChartNum k i)) =
      inc.mapMatrix ((eval z).mapMatrix (jacobianNumerator 0 (affineChartDen k) A)) +
      t • inc.mapMatrix ((eval z).mapMatrix (jacobianNumerator 0 (affineChartDen k) (affineChartNum k))) := by
  intro inc
  have hd : map inc (affineChartDen (K := K) k) = affineChartDen (K := T) k := by
    cases k <;> simp [affineChartDen]
  have hn (i) : map inc (affineChartNum (K := K) k i) = affineChartNum (K := T) k i := by
    cases he : chartIndex k i <;> simp [affineChartNum, he]
  ext i j
  simp only [jacobianNumerator, map_zero, zero_mul, Matrix.scalar, zero_add,
    RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, map_sub, map_mul, map_add, pderiv_C_mul, eval_C]
  rw [← hd, ← hn, pderiv_map, pderiv_map, pderiv_map]
  simp only [← map_eval]
  ring

/-- The actual affine-coordinate displacement determinant is a nonzero polynomial over
the rational deformation field, in every characteristic. -/
theorem affineDisplacementJacobian_generic [Algebra (Polynomial K) T] [IsScalarTower K (Polynomial K) T]
    [IsFractionRing (Polynomial K) T] (k : Option (Fin m)) (A : Fin m → MvPolynomial (Fin m) K) :
    affineDisplacementJacobian k (algebraMap (Polynomial K) T Polynomial.X)
      (fun i => map (algebraMap K T) (A i)) ≠ 0 := by
  let z : Fin m → K := fun i => if k = some i then 1 else 0
  let inc := algebraMap K T
  let lift := algebraMap (Polynomial K) T
  have hB : ((eval z).mapMatrix (jacobianNumerator 0 (affineChartDen k) (affineChartNum k))).det ≠ 0 := by
    rw [chart_jacobian_at_axis (K := K) k, Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    split <;> simp
  have hn := generic_two_matrix inc lift (IsFractionRing.injective _ _)
    (fun a => (IsScalarTower.algebraMap_apply K (Polynomial K) T a).symm)
    ((eval z).mapMatrix (jacobianNumerator 0 (affineChartDen k) A)) _ hB
  intro hz
  have h := congrArg (eval (inc ∘ z)) hz
  change eval (inc ∘ z) (jacobianNumerator 0 (affineChartDen k)
    (fun i => map inc (A i) + C (lift Polynomial.X) * affineChartNum k i)).det = _ at h
  rw [RingHom.map_det, affine_displacement_pencil, map_zero] at h
  exact hn h

/-- A degree bound on the affine displacement determinant, independent of the target. -/
theorem affineDisplacementJacobian_degree (k : Option (Fin m)) (t : T)
    (A : Fin m → MvPolynomial (Fin m) T) {d : ℕ} (hd : 1 ≤ d) (hA : ∀ i, (A i).totalDegree ≤ d) :
    (affineDisplacementJacobian k t A).totalDegree ≤ m*(2*d) := by
  obtain ⟨hb, hn⟩ := affineChart_degrees (K := T) k
  have h (i) : (A i + C t * affineChartNum k i).totalDegree ≤ d := by
    apply (totalDegree_add ..).trans (max_le (hA i) _)
    exact (totalDegree_mul ..).trans (by simpa using (hn i).trans hd)
  simpa [affineDisplacementJacobian] using jacobianNumerator_det_degree 0 _ _ (hb.trans hd) h

/-- Nonvanishing of the target-independent numerator at a root gives a nonsingular
Jacobian for the actual cleared affine equations. -/
theorem nonsingular_affineRow (k : Option (Fin m)) (t : T) (A : Fin m → MvPolynomial (Fin m) T)
    (v : Fin m → T) (x : Fin m → L) (hroot : ∀ i, aeval x (affineRow k t A v i) = 0)
    (hn : aeval x (affineDisplacementJacobian k t A) ≠ 0) :
    (Matrix.of fun i j => aeval x (pderiv j (affineRow k t A v i))).det ≠ 0 := by
  let P := fun i => A i + C t * affineChartNum k i
  let den := affineChartDen (K := T) k
  have hr (i) : aeval x (P i) = algebraMap T L (t*v i) * aeval x den := by
    have h := hroot i
    change aeval x (P i - C _ * den) = 0 at h
    simpa only [map_sub, map_mul, aeval_C, sub_eq_zero] using h
  have he : (aeval x).mapMatrix (jacobianNumerator 0 den P) =
      (aeval x den) • (Matrix.of fun i j => aeval x (pderiv j (affineRow k t A v i))) := by
    ext i j
    change _ = _ * aeval x (pderiv j (P i - C (t*v i) * den))
    rw [(pderiv j).map_sub, pderiv_C_mul]
    simp only [jacobianNumerator, map_zero, zero_mul, Matrix.scalar, zero_add, AlgHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.of_apply, map_sub, map_mul, aeval_C, hr]
    ring
  change aeval x (jacobianNumerator 0 den P).det ≠ 0 at hn
  rw [(aeval x).map_det, he, Matrix.det_smul] at hn
  exact (mul_ne_zero_iff.mp hn).2

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchAffineTarget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {I K T L : Type*} [Field K] [Field T] [Field L] [Algebra K T] [Algebra K L]
  [Algebra T L] [IsScalarTower K T L] {m d D : ℕ}

/-- On any finite-parameter point of the graph the affine determinant is recovered
from the exceptional polynomial by a nonzero power of the boundary coordinate. -/
theorem aeval_affineChartException (k : Option (Fin m)) (t : T) (A : Fin m → MvPolynomial (Fin m) T)
    (s : ℕ) (hD : (affineDisplacementJacobian k t A).totalDegree ≤ s)
    (z : Option (Fin m) ⊕ I → L) (x : Fin m → L) (hx : ∀ i, x i * z (.inl none) = z (.inl (some i))) :
    aeval z (affineChartException k t A s) =
      z (.inl none) * (aeval x (affineDisplacementJacobian k t A) * z (.inl none)^s) := by
  rw [affineChartException, map_mul, aeval_X, eval_clearedSubstitution z x _ _
    (fun i => by simpa only [aeval_X] using hx i) _ hD, aeval_X]

private theorem graph_affine_exception (Y : I → MvPolynomial (Fin m) T) (k : Option (Fin m))
    (t : T) (A : Fin m → MvPolynomial (Fin m) T) (s : ℕ)
    (hD : (affineDisplacementJacobian k t A).totalDegree ≤ s) (hne : affineDisplacementJacobian k t A ≠ 0) :
    graphChartMap Y k (affineChartException k t A s) ≠ 0 := by
  let z := graphValues Y k
  let x := affineParameter m T
  let u := homogeneousParameters (Fin m) T
  have hu : u k ≠ 0 := by
    cases k with
    | none => exact one_ne_zero
    | some i => exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (X_ne_zero i)
  have hfront : z (.inl none) ≠ 0 := div_ne_zero one_ne_zero hu
  have hx (i) : x i * z (.inl none) = z (.inl (some i)) := by
    change x i * (1 / u k) = x i / u k
    rw [one_div, div_eq_mul_inv]
  rw [← graphChartAlgHom_toRingHom]
  change aeval z _ ≠ 0
  rw [aeval_affineChartException _ _ _ _ hD z x hx]
  change _ * (aeval (affineParameter m T) _ * _) ≠ 0
  rw [eval_affineParameter]
  exact mul_ne_zero hfront (mul_ne_zero
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hne) (pow_ne_zero _ hfront))

/-- A single bounded finite constant extension and target avoiding the boundary and
the singular locus of the original affine rows. The underlying row polynomial family
is obtained by clearing degree-one slices on the chart. -/
theorem exists_good_affine_target (E₀ : Type*) [Field E₀] [Fintype E₀] [Algebra E₀ K] [IsAlgClosed K]
    [Infinite T] [Algebra (Polynomial K) T] [IsScalarTower K (Polynomial K) T]
    [IsFractionRing (Polynomial K) T] (Y : I → MvPolynomial (Fin m) T) (k : Option (Fin m))
    (hY : ∀ i, (Y i).totalDegree ≤ d) (A : Fin m → MvPolynomial (Fin m) K)
    (hD : 1 ≤ D) (hA : ∀ i, (A i).totalDegree ≤ D)
    (ψ : Fin m → MvPolynomial (Option (Fin m) ⊕ I) T) (hψ : ∀ i, (ψ i).totalDegree ≤ 1) :
    let t := algebraMap (Polynomial K) T Polynomial.X
    let exc : MvPolynomial (Option (Fin m) ⊕ I) T :=
      affineChartException k t (fun i => map (algebraMap K T) (A i)) (m*(2*D))
    ∃ E : IntermediateField E₀ K, Finite E ∧ Nat.card E ≤ Fintype.card E₀ * max (displacementDegree m d D) 1 ∧
      ∃ (v : Fin m → E) (f : MvPolynomial (Fin m) T), eval (fun i => algebraMap K T (v i : K)) f ≠ 0 ∧
        ∃ q, graphChartMap Y k (aeval ψ f - exc*q) = 0 := by
  classical
  let t := algebraMap (Polynomial K) T Polynomial.X
  let A' (i) := map (algebraMap K T) (A i)
  let s := m*(2*D)
  let exc : MvPolynomial (Option (Fin m) ⊕ I) T := affineChartException k t A' s
  have hD' : (affineDisplacementJacobian k t A').totalDegree ≤ s :=
    affineDisplacementJacobian_degree k t A' hD (fun i => by
      simpa only [A', totalDegree, support_map_of_injective _ (algebraMap K T).injective] using hA i)
  have hn : graphChartMap Y k exc ≠ 0 :=
    graph_affine_exception Y k t A' s hD' (affineDisplacementJacobian_generic k A)
  have hdeg : exc.totalDegree ≤ s+1 := by
    apply (totalDegree_mul ..).trans
    rw [totalDegree_X, Nat.add_comm]
    apply Nat.add_le_add_right
    simpa only [Nat.mul_one] using clearedSubstitution_degree (K := T) (σ := Option (Fin m) ⊕ I) (X (.inl none)) (fun i => X (.inl (some i)))
      (d := 1) (e := s) (by simp) (fun _ => by simp) (affineDisplacementJacobian k t A') hD'
  obtain ⟨f, hf, hfd, q, hq⟩ := graphChart_bad_locus Y k hY exc ψ hn hdeg
    (fun i => (hψ i).trans (by omega))
  obtain ⟨E, hE, hlo, hhi⟩ := exists_gridExtension E₀ K (displacementDegree m d D)
  let := Fintype.ofFinite E
  let inc := (algebraMap K T).comp E.subtype
  have hfdeg : f.totalDegree ≤ displacementDegree m d D := hfd
  obtain ⟨v, hv⟩ := exists_constants_avoiding inc (fun _ : Fin 1 => f) (fun _ => hf)
    (by simpa [← Nat.card_eq_fintype_card] using hfdeg.trans_lt hlo)
  exact ⟨E, hE, hhi, v, f, hv 0, q, hq⟩

/-- At a root on the good constant fiber the square system in the original affine
parameters has nonzero Jacobian. The chart point only needs the original field equations. -/
theorem good_affine_target_nonsingular [Infinite K] (Y : I → MvPolynomial (Fin m) K)
    (k : Option (Fin m)) (t : T) (A : Fin m → MvPolynomial (Fin m) T) (s : ℕ)
    (hD : (affineDisplacementJacobian k t A).totalDegree ≤ s)
    (ψ : Fin m → MvPolynomial (Option (Fin m) ⊕ I) T)
    (f : MvPolynomial (Fin m) T) (q : MvPolynomial (Option (Fin m) ⊕ I) T)
    (he : graphChartMap (fun i => map (algebraMap K T) (Y i)) k
      (aeval ψ f - affineChartException k t A s * q) = 0)
    (z : Option (Fin m) ⊕ I → L)
    (hz : RingHom.ker (graphChartMap Y k) ≤ RingHom.ker (aeval (R := K) z).toRingHom)
    (v : Fin m → T) (hv : eval v f ≠ 0) (hψ : ∀ i, aeval z (ψ i) = algebraMap T L (v i)) :
    z (.inl none) ≠ 0 ∧
      let x := fun i => z (.inl (some i)) / z (.inl none)
      (∀ i, aeval x (affineRow k t A v i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv j (affineRow k t A v i))).det ≠ 0 := by
  have he' : aeval z (aeval ψ f - affineChartException k t A s * q) = 0 :=
    graphChart_kernel_baseChange Y k z hz he
  rw [map_sub, sub_eq_zero, map_mul, ← AlgHom.comp_apply (aeval z) (aeval ψ), comp_aeval, funext hψ] at he'
  have hf : aeval (fun i => algebraMap T L (v i)) f ≠ 0 := by
    change eval₂ (algebraMap T L) ((algebraMap T L) ∘ v) f ≠ 0
    rw [← eval_map, ← map_eval]
    exact (map_ne_zero_iff _ (algebraMap T L).injective).mpr hv
  rw [he', mul_ne_zero_iff] at hf
  have hn := hf.1
  rw [affineChartException, map_mul, aeval_X, mul_ne_zero_iff] at hn
  let x (i) := z (.inl (some i)) / z (.inl none)
  have hx (i) : x i * z (.inl none) = z (.inl (some i)) := div_mul_cancel₀ _ hn.1
  have h := hf.1
  rw [aeval_affineChartException k t A s hD z x hx, mul_ne_zero_iff, mul_ne_zero_iff] at h
  exact ⟨hn.1, fun hroot => nonsingular_affineRow k t A v x hroot h.2.1⟩

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchGraphFiber
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate VPVNP.SliceGeometry

variable {h : ℕ} {ι K : Type*} [Field K] [IsAlgClosed K] [Fintype ι]

private theorem bounded_chart_equations (Y : ι → MvPolynomial (Fin h) K) (d : ℕ)
    (hY : ∀ i, (Y i).totalDegree ≤ d) (k : Option (Fin h))
    (hk : homogeneousParameters (Fin h) K k ≠ 0) (w : Option (Fin h) ⊕ ι → K)
    (hw : w ∉ zeroLocus K (RingHom.ker (graphChartMap Y k))) :
    ∃ p : MvPolynomial (Option (Fin h) ⊕ ι) K, p.totalDegree ≤ graphFiberDegree h d ∧
      graphChartMap Y k p = 0 ∧ eval w p = 1 := by
  let inc := algebraMap (MvPolynomial (Fin h) K) (ParameterField (Fin h) K)
  let u : Option (Fin h) → MvPolynomial (Fin h) K := fun i => i.elim 1 X
  have ui (j : Option (Fin h)) : inc (u j) = homogeneousParameters (Fin h) K j := by
    cases j <;> simp [u, homogeneousParameters, inc]
  let b := u k
  let a : Option (Fin h) ⊕ ι → MvPolynomial (Fin h) K := Sum.elim u (fun i => Y i * b)
  have hden : inc b ≠ 0 := (ui k) ▸ hk
  have hb : b ≠ 0 := fun e => hden (by rw [e, map_zero])
  have hud (j : Option (Fin h)) : (u j).totalDegree ≤ 1 := by cases j <;> simp [u]
  have had (j) : (a j).totalDegree ≤ d+1 := by
    cases j with
    | inl j => exact (hud j).trans (by omega)
    | inr i => exact (totalDegree_mul ..).trans (Nat.add_le_add (hY i) (hud k))
  have eq (p : MvPolynomial (Option (Fin h) ⊕ ι) K) :
      aeval (fun j => inc (a j) / inc b) p = graphChartMap Y k p := by
    rw [← graphChartAlgHom_toRingHom]
    change aeval _ p = aeval _ p
    congr 2
    funext j
    cases j with
    | inl j => exact congrArg₂ (· / ·) (ui j) (ui k)
    | inr i =>
      change inc (Y i * b) / inc b = inc (eval₂Hom C Y (X i))
      rw [map_mul, mul_div_cancel_right₀ _ hden, eval₂Hom_X']
  rw [mem_zeroLocus_iff] at hw
  push Not at hw
  obtain ⟨q, hq, hqw⟩ := hw
  obtain ⟨p, hp, hz, he⟩ := bounded_rational_separator b a w hb ((hud k).trans (by omega)) had q
    (by rw [eq]; exact hq) (by simpa using hqw)
  exact ⟨p, hp.trans (le_max_right ..), (eq p) ▸ hz, he⟩

/-- The geometric fiber has bounded-degree defining equations in the chart coordinates
only. The number of outputs affects neither the degree cutoff nor the number of
variables in the returned polynomials. -/
theorem graphFiber_equations (Y : ι → MvPolynomial (Fin h) K) (c : ι → K) (d : ℕ)
    (hY : ∀ i, (Y i).totalDegree ≤ d) (k : Option (Fin h))
    (hk : homogeneousParameters (Fin h) K k ≠ 0) :
    ∃ S : Finset (MvPolynomial (Fin (h+1)) K),
      (∀ q ∈ S, q.totalDegree ≤ graphFiberDegree h d) ∧
      graphFiber Y c k = {z | ∀ q ∈ S, eval z q = 0} := by
  classical
  let g : Option (Fin h) ⊕ ι → MvPolynomial (Fin (h+1)) K :=
    Sum.elim (fun j => X ((_root_.finSuccEquiv h).symm j)) (fun i => C (c i))
  let P := {p : MvPolynomial (Option (Fin h) ⊕ ι) K |
    p.totalDegree ≤ graphFiberDegree h d ∧ graphChartMap Y k p = 0}
  let U := aeval g '' P
  have evalg (z : Fin (h+1) → K) (p : MvPolynomial (Option (Fin h) ⊕ ι) K) :
      eval z (aeval g p) = eval (Sum.elim (z ∘ (_root_.finSuccEquiv h).symm) c) p := by
    rw [map_aeval]
    have idc : (eval z).comp (algebraMap K (MvPolynomial (Fin (h+1)) K)) = RingHom.id K := by
      ext x; simp
    rw [idc]
    change eval₂Hom (RingHom.id K) _ p = eval₂Hom (RingHom.id K) _ p
    congr 2
    funext j; cases j <;> simp [g]
  have hu : graphFiber Y c k = zeroLocus K (Ideal.span U) := by
    ext z
    rw [zeroLocus_span]
    change (_ ∈ zeroLocus K _) ↔ ∀ q ∈ U, aeval z q = 0
    constructor
    · intro hz q hq
      obtain ⟨p, hp, rfl⟩ := hq
      simpa only [aeval_eq_eval, evalg] using hz p hp.2
    · intro hall
      by_contra hz
      obtain ⟨p, hp, he, h1⟩ := bounded_chart_equations Y d hY k hk _ hz
      have := hall (aeval g p) ⟨p, ⟨hp, he⟩, rfl⟩
      rw [aeval_eq_eval, evalg, h1] at this
      exact one_ne_zero this
  obtain ⟨S, hsub, hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset U).mp
    (IsNoetherian.noetherian (Ideal.span U))
  refine ⟨S, fun q hq => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hsub hq
    exact (totalDegree_affine_substitution p g (fun i => by cases i <;> simp [g])).trans hp.1
  · rw [hu, show Ideal.span U = Ideal.span (↑S : Set _) from hs, zeroLocus_span]
    simp [aeval_eq_eval]

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchWeightedGraph
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I J K : Type*} [Field K] [Fintype J]

/-- Evaluating the graph point gives the weighted sum of all equations at that point. -/
theorem eval_weightedGraph (e : J → ℕ) (f : J → MvPolynomial I K) (v : I → K) (a : K) :
    ((weightedGraph e f).map (eval v)).eval a = ∑ j, eval v (f j) * a^(e j) := by
  simp [weightedGraph, Polynomial.map_sum, Polynomial.eval_finsetSum]

/-- Each original equation is recovered from its designated coefficient. -/
theorem weightedGraph_coeff (e : J → ℕ) (he : Function.Injective e) (f : J → MvPolynomial I K)
    (j : J) : (weightedGraph e f).coeff (e j) = f j := by
  classical
  simp [weightedGraph, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, he.eq_iff]

/-- The weighted polynomial is zero precisely on the common zero locus of the residuals. -/
theorem map_weightedGraph_eq_zero_iff (e : J → ℕ) (he : Function.Injective e)
    (f : J → MvPolynomial I K) (v : I → K) :
    (weightedGraph e f).map (eval v) = 0 ↔ ∀ j, eval v (f j) = 0 := by
  constructor
  · intro hz j
    have h := congrArg (Polynomial.coeff · (e j)) hz
    simpa only [Polynomial.coeff_map, weightedGraph_coeff e he, Polynomial.coeff_zero] using h
  · intro h
    simp [weightedGraph, Polynomial.map_sum, h]

/-- Uniform degree bounds for the univariate weighting and each of its graph coefficients. -/
theorem weightedGraph_bounds (e : J → ℕ) (he : Function.Injective e) (B : ℕ) (hB : ∀ j, e j ≤ B)
    (f : J → MvPolynomial I K) (hf : ∀ j, (f j).totalDegree ≤ 1) :
    (weightedGraph e f).natDegree ≤ B ∧ ∀ i, ((weightedGraph e f).coeff i).totalDegree ≤ 1 := by
  classical
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ =>
    (Polynomial.natDegree_monomial_le _).trans (hB j)), fun i => ?_⟩
  by_cases h : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := h
    rw [weightedGraph_coeff e he]
    exact hf _
  · have hn (j) : e j ≠ i := fun h' => h ⟨j,h'⟩
    simp [weightedGraph, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hn]

variable {ι : Type*} {h : ℕ} [Fintype ι]

omit [Fintype ι] in
/-- The full graph base locus of these residuals is a finite set whenever the pinned
fiber in the parameter chart is finite. -/
theorem finite_residual_base {E : Type*} [Field E] [Algebra E K]
    (Y : ι → MvPolynomial (Fin h) K) (c : ι → K) (k : Option (Fin h))
    (s : Finset (Fin (h+1))) (a : Fin (h+1) → E)
    (hpin : (VPVNP.SliceGeometry.pinnedPoints (graphFiber Y c k) s a).Finite) :
    {w ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) |
      ∀ j, eval w (fiberResiduals c s (algebraMap E K ∘ a) j) = 0}.Finite := by
  let expand (z : Fin (h+1) → K) := Sum.elim (z ∘ (_root_.finSuccEquiv h).symm) c
  apply (hpin.image expand).subset
  intro w hw
  let z := fun i : Fin (h+1) => w (.inl ((_root_.finSuccEquiv h) i))
  have he : expand z = w := by
    funext j
    cases j with
    | inl i => simp [expand, z]
    | inr i =>
      change c i = w (.inr i)
      exact (sub_eq_zero.mp (by simpa [fiberResiduals] using hw.2 (.inl i))).symm
  refine ⟨z, ⟨?_, ?_⟩, he⟩
  · change expand z ∈ zeroLocus K (RingHom.ker (graphChartMap Y k))
    rw [he]; exact hw.1
  · intro i hi
    exact sub_eq_zero.mp (by simpa [z, fiberResiduals] using hw.2 (.inr ⟨i,hi⟩))

omit [Fintype ι] in
/-- All fiber residuals are affine-linear, so no output degree is incurred in the
incidence algebra before composing with the parametrization. -/
theorem fiberResiduals_degree (c : ι → K) (s : Finset (Fin (h+1))) (a : Fin (h+1) → K)
    (j : ι ⊕ s) : (fiberResiduals c s a j).totalDegree ≤ 1 := by
  cases j with
  | inl j => exact (totalDegree_sub_C_le ..).trans (totalDegree_X _).le
  | inr i => exact (totalDegree_sub_C_le ..).trans (totalDegree_X _).le

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchMixture
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial Incidence

variable {I K : Type*} [Field K] [IsAlgClosed K] [Fintype I] {h : ℕ}

omit [IsAlgClosed K] in
/-- Over a sufficiently large finite grid, the weighted equations admit exactly `h`
scalar specializations with a finite intersection on the graph. -/
theorem finite_weighted_graph_slice {E : Type*} [Field E] [Fintype E] (embed : E →+* K)
    (Y : I → MvPolynomial (Fin h) K) (k : Option (Fin h)) {d B : ℕ}
    (hY : ∀ i, (Y i).totalDegree ≤ d) (hh : 0 < h)
    (F : Polynomial (MvPolynomial (Option (Fin h) ⊕ I) K)) (hF : F.natDegree ≤ B)
    (hFc : ∀ j, (F.coeff j).totalDegree ≤ 1)
    (base : {v ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) | F.map (eval v) = 0}.Finite)
    (hsize : mixtureBound h B (Fintype.card (Option (Fin h) ⊕ I)) (d+1) < Fintype.card E) :
    ∃ a : Fin h → E, {v ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) |
      ∀ j, (F.map (eval v)).eval (embed (a j)) = 0}.Finite := by
  classical
  obtain ⟨den, num, hden, hd, hn, hg⟩ := graphValues_rational Y k hY
  let rrel (r : Fin B) (i : Option (Fin h) ⊕ I) :=
    exists_root_relation (affineParameter h K) (graphValues Y k) den num hden
      (hd.trans (by omega : 1 ≤ d+1)) hn hg (X i) (F.coeff (r.val+1))
      (fun j : Fin (r.val+1) => F.coeff j.val) (by simp) (hFc _) (fun _ => hFc _)
  choose W hw hdeg hspec using rrel
  have hD (r : Fin B) (i : Option (Fin h) ⊕ I) :
      (W r i).totalDegree ≤ (h+1)*radius h B (d+1) := by
    apply (hdeg r i).trans
    unfold radius
    gcongr
    exact r.isLt
  obtain ⟨a, ha⟩ := finite_coordinate_strata embed W _ hw hD (by simpa [mixtureBound] using hsize)
  refine ⟨a, (base.union ha).subset ?_⟩
  intro v hv
  by_cases he : F.map (eval v) = 0
  · exact Or.inl ⟨hv.1, he⟩
  obtain ⟨r, hr, hroots⟩ := top_stratum_of_roots F v (embed ∘ a) hh hF he hv.2
  apply Or.inr
  apply Set.mem_iUnion.mpr
  refine ⟨r, fun i => ?_⟩
  have hgraph (p : MvPolynomial (Option (Fin h) ⊕ I) K) (hp : aeval (graphValues Y k) p = 0) :
      eval v p = 0 := by
    rw [← aeval_eq_eval]
    apply hv.1 p
    rw [← graphChartAlgHom_toRingHom]
    exact hp
  simpa only [eval_X] using hspec r i v (embed ∘ a) hgraph hr hroots

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveIsolated
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- For a deformation of finitely many cuts in an affine presentation, a
character at a retained point is minimal over the special-fiber ideal. -/
theorem isolated_point_of_finite_fiber {K R σ ι : Type*}
    [Field K] [IsAlgClosed K] [Finite σ] [CommRing R] [Algebra K R]
    (ρ : MvPolynomial σ K →+* R) (surj : Function.Surjective ρ)
    (D : ι → MvPolynomial σ K) (δ : ι → Polynomial R)
    (constant : ∀ i, (δ i).eval 0 = ρ (D i))
    (finite : {x ∈ zeroLocus K (RingHom.ker ρ) | ∀ i, eval x (D i) = 0}.Finite)
    (χ : R →ₐ[K] K) (retained : ∀ i, χ (ρ (D i)) = 0) :
    RingHom.ker (Polynomial.aevalTower χ 0) ∈
      (Ideal.span (Set.range δ) ⊔ Ideal.span {Polynomial.X}).minimalPrimes := by
  let m := RingHom.ker (Polynomial.aevalTower χ 0)
  let e := Polynomial.evalRingHom (0 : R)
  have esurj : Function.Surjective e := fun r => ⟨Polynomial.C r, Polynomial.eval_C⟩
  have hcomp : (Polynomial.aevalTower χ 0).toRingHom = χ.toRingHom.comp e := by
    apply Polynomial.ringHom_ext
    · intro r
      change (Polynomial.aevalTower χ 0) (Polynomial.C r) = χ ((Polynomial.C r).eval 0)
      rw [Polynomial.aevalTower_C, Polynomial.eval_C]
    · change (Polynomial.aevalTower χ 0) Polynomial.X = χ (Polynomial.X.eval 0)
      rw [Polynomial.aevalTower_X, Polynomial.eval_X, map_zero]
  have hm : m.IsMaximal := RingHom.ker_isMaximal_of_surjective (Polynomial.aevalTower χ 0)
    fun r => ⟨algebraMap K _ r, (Polynomial.aevalTower χ 0).commutes r⟩
  refine ⟨⟨hm.isPrime, sup_le (Ideal.span_le.mpr (Set.range_subset_iff.mpr ?_))
    ((Ideal.span_le.mpr ∘ Set.singleton_subset_iff.mpr) (Polynomial.aevalTower_X χ 0))⟩, ?_⟩
  · intro i
    change (Polynomial.aevalTower χ 0).toRingHom (δ i) = 0
    rw [hcomp]
    change χ ((δ i).eval 0) = 0
    rw [constant, retained]
  · intro Q hQ hQm
    let :=  hQ.1
    have kerle : RingHom.ker e ≤ Q := by
      simpa [e, Polynomial.ker_evalRingHom] using (le_sup_right.trans hQ.2)
    let J := Q.map e
    have : J.IsPrime := Ideal.map_isPrime_of_surjective esurj kerle
    have hd (i : ι) : D i ∈ J.comap ρ := by
      have inc : Ideal.span (Set.range δ) ≤ Q := le_sup_left.trans hQ.2
      have mem : δ i ∈ Q := inc (Ideal.subset_span (Set.mem_range_self i))
      change ρ (D i) ∈ Q.map e
      rw [← constant]
      exact Ideal.mem_map_of_mem e mem
    have : (J.comap ρ).IsMaximal := prime_isMaximal_of_finite_locus (J.comap ρ)
      (finite.subset (fun x hx => ⟨fun p hp => hx p
        (show ρ p ∈ J from (RingHom.mem_ker.mp hp) ▸ J.zero_mem),
        fun i => hx (D i) (hd i)⟩))
    have hJ : ((J.comap ρ).map ρ).IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le surj
      (fun _ hx => show _ ∈ J from (RingHom.mem_ker.mp hx) ▸ J.zero_mem)
    have : J.IsMaximal := by simpa only [Ideal.map_comap_of_surjective ρ surj] using hJ
    have hQmax := Ideal.comap_isMaximal_of_surjective e esurj (K := J)
    rw [show J.comap e = Q from (Ideal.comap_map_of_surjective e esurj Q).trans
      (sup_eq_left.mpr kerle)] at hQmax
    exact (hQmax.eq_of_le hm.ne_top hQm).ge

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchFiniteCuts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.SliceGeometry

variable {E₀ K I : Type*} [Field E₀] [Fintype E₀] [Field K] [IsAlgClosed K] [Algebra E₀ K]
  [Fintype I] {h : ℕ}

omit [Fintype I] in
private theorem exponent_inj (e : I → ℕ) (B : ℕ) (he : Function.Injective e) (hB : ∀ j, e j < B)
    (s : Finset (Fin (h+1))) : Function.Injective (residualExponent e B s) := by
  intro x y eq
  cases x with
  | inl i =>
    cases y with
    | inl j => exact congrArg Sum.inl (he eq)
    | inr j => change e i = B + _ + 1 at eq; have := hB i; omega
  | inr i =>
    cases y with
    | inl j => change B + _ + 1 = e j at eq; have := hB j; omega
    | inr j =>
      apply congrArg Sum.inr
      apply (Fintype.equivFin s).injective
      apply Fin.ext
      change B + _ + 1 = B + _ + 1 at eq
      omega

/-- Every actual weighted row is affine in the graph coordinates. -/
theorem graphSliceRow_degree {E : Type*} [Field E] (c : I → E) (s : Finset (Fin (h+1)))
    (p : Fin (h+1) → E) (e : I → ℕ) (B : ℕ) (a : E) :
    (graphSliceRow c s p e B a).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro j _
  simpa only [totalDegree_C, add_zero] using
    (totalDegree_mul (fiberResiduals c s p j) (C (a ^ residualExponent e B s j))).trans
      (Nat.add_le_add_right (fiberResiduals_degree c s p j) _)

omit [IsAlgClosed K] in
private theorem eval_row_map {E : Type*} [Field E] (i : E →+* K) (c : I → E)
    (s : Finset (Fin (h+1))) (p : Fin (h+1) → E) (e : I → ℕ) (B : ℕ) (a : E)
    (z : Option (Fin h) ⊕ I → K) :
    eval z (map i (graphSliceRow c s p e B a)) =
      ((weightedGraph (residualExponent e B s) (fiberResiduals (i ∘ c) s (i ∘ p))).map (eval z)).eval (i a) := by
  rw [eval_weightedGraph]
  simp only [graphSliceRow, map_sum, map_mul, map_C, eval_C, map_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases j <;> simp [fiberResiduals]

/-- One finite extension, at most `h+1` coordinate pins and exactly `h` weighted rows
give a finite nonempty special fiber containing a point with the required outputs. -/
theorem exists_finite_slices (Y : I → MvPolynomial (Fin h) K) (c : I → E₀) (e : I → ℕ)
    (d B : ℕ) (hh : 0 < h) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (he : Function.Injective e) (hB : ∀ i, e i < B)
    (hc : (algebraMap E₀ K) ∘ c ∈ imageClosure (Set.range (fun x : Fin h → K => fun i => eval x (Y i)))) :
    ∃ (k : Option (Fin h)) (E : IntermediateField E₀ K), Finite E ∧
      Nat.card E ≤ Fintype.card E₀ * max (sliceGridBound h d B (Fintype.card I)) 1 ∧
      homogeneousParameters (Fin h) K k ≠ 0 ∧
      ∃ (s : Finset (Fin (h+1))) (p : Fin (h+1) → E) (a : Fin h → E),
        let D := fun i => map E.subtype (graphSliceRow ((algebraMap E₀ E) ∘ c) s p e B (a i))
        let cut := {v ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) | ∀ i, eval v (D i) = 0}
        cut.Finite ∧ ∃ z, Sum.elim z ((algebraMap E₀ K) ∘ c) ∈ cut := by
  classical
  let ck := (algebraMap E₀ K) ∘ c
  obtain ⟨k, z, hk, _, hz⟩ := exists_graphChart_point Y ck hc
  obtain ⟨S, hS, hs⟩ := graphFiber_equations Y ck d hY k hk
  have hm : z ∘ (_root_.finSuccEquiv h) ∈ graphFiber Y ck k := by
    change Sum.elim ((z ∘ (_root_.finSuccEquiv h)) ∘ (_root_.finSuccEquiv h).symm) ck ∈ zeroLocus K _
    simpa [Function.comp_assoc] using hz
  have hv : graphFiber Y ck k = {x | ∀ q : S, eval x q.val = 0} := by simp [hs]
  obtain ⟨E, hE, hlo, hhi⟩ := exists_gridExtension E₀ K (sliceGridBound h d B (Fintype.card I))
  let := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card] at hlo
  have hgrid : fiberPinBound (h+1) (graphFiberDegree h d) < Fintype.card E := (le_max_left ..).trans_lt hlo
  rw [hv] at hm
  obtain ⟨s,p,hp0,hp,_⟩ := finite_fiber_by_subfield_pins (K := E) (le_max_left ..)
    (fun q : S => q.val) (fun q => hS _ q.property) ⟨_,hm⟩ hgrid
  rw [← hv] at hp0 hp
  let idx := residualExponent e B s
  let residual := fiberResiduals ck s (E.subtype ∘ p)
  let F := weightedGraph idx residual
  have hidx : Function.Injective idx := exponent_inj e B he hB s
  have hbound (j) : idx j ≤ B+h+1 := by
    cases j with
    | inl i => exact (hB i).le.trans (by omega)
    | inr i =>
      have hj := ((Fintype.equivFin s) i).isLt
      have hcard := s.card_le_univ
      simp only [Fintype.card_coe, Fintype.card_fin] at *
      change B + _ + 1 ≤ B+h+1; omega
  obtain ⟨hFd,hFc⟩ := weightedGraph_bounds idx hidx _ hbound residual (fun j => fiberResiduals_degree ck s _ j)
  have hbase : {v ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) | F.map (eval v) = 0}.Finite := by
    simp only [F, map_weightedGraph_eq_zero_iff idx hidx]
    exact finite_residual_base Y ck k s p hp
  have hsize : mixtureBound h (B+h+1) (Fintype.card (Option (Fin h) ⊕ I)) (d+1) < Fintype.card E :=
    by simpa [Fintype.card_sum] using
      lt_of_le_of_lt (le_max_right _ _ : mixtureBound h (B+h+1) ((h+1)+Fintype.card I) (d+1) ≤
        sliceGridBound h d B (Fintype.card I)) hlo
  obtain ⟨a,ha⟩ := finite_weighted_graph_slice E.subtype Y k hY hh F hFd hFc hbase hsize
  have evalRow (w : Option (Fin h) ⊕ I → K) (j : Fin h) :
      eval w (map E.subtype (graphSliceRow ((algebraMap E₀ E) ∘ c) s p e B (a j))) =
        (F.map (eval w)).eval (E.subtype (a j)) :=
    eval_row_map (E := E) E.subtype _ s p e B (a j) w
  refine ⟨k,E,hE,hhi,hk,s,p,a,?_,?_⟩
  · apply ha.subset
    intro w hw
    exact ⟨hw.1, fun j => (evalRow w j).symm.trans (hw.2 j)⟩
  · obtain ⟨z',hz'⟩ := hp0
    let w := Sum.elim (z' ∘ (_root_.finSuccEquiv h).symm) ck
    have hzero : ∀ j, eval w (residual j) = 0 := by
      intro j
      cases j with
      | inl i => simp [residual, w, fiberResiduals]
      | inr i =>
        simp only [residual, w, fiberResiduals, Sum.elim_inr, eval_sub, eval_X, eval_C,
          Sum.elim_inl, Function.comp_apply, Equiv.symm_apply_apply, sub_eq_zero]
        exact hz'.2 i.val i.property
    refine ⟨_,hz'.1,fun j => ?_⟩
    have h0 := (map_weightedGraph_eq_zero_iff idx hidx residual w).mpr hzero
    exact (evalRow w j).trans (by simp only [F, h0, Polynomial.eval_zero])

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchParseFamily
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP ParseTable BranchSpecialization

/-- Numbering the parameters and casting the coefficients preserves the parse-degree bound. -/
theorem numberedTable_degree (K : Type*) [Field K] (v k s : ℕ) (ν : DegreeMonomial (Fin v) (k+1)) :
    (numberedTable K v k s ν).totalDegree ≤ 2*k+1 :=
  (totalDegree_rename_le ..).trans ((Finset.sup_mono (support_map_subset _ _)).trans (table_degree_le _ _ _ _))

/-- A nonempty variable set supplies a terminal label and a nonempty parameter chart. -/
theorem parameterCount_pos {v : ℕ} (hv : 0 < v) (k s : ℕ) : 0 < parameterCount v k s := by
  let : Nonempty (GrammarLabel (Fin v) (State (Fin v) s) (k+1)) := ⟨Sum.inl (0,⟨0,hv⟩)⟩
  exact Fintype.card_pos

/-- Renaming the label parameters by their enumeration preserves the actual image set. -/
theorem numberedTable_image (K : Type*) [Field K] (v k s : ℕ) :
    polynomialImage (numberedTable K v k s) =
      polynomialImage (fun i => map (Int.castRingHom K) (table (Fin v) k s i)) :=
  polynomialImage_rename (Fintype.equivFin _) _

/-- The field change of the numbered table is the coefficientwise extension of the table. -/
theorem numberedTable_map {E K : Type*} [Field E] [Field K] (i : E →+* K) (v k s : ℕ)
    (ν : DegreeMonomial (Fin v) (k+1)) :
    map i (numberedTable E v k s ν) = numberedTable K v k s ν := by
  rw [numberedTable, numberedTable, map_rename, map_map]
  exact congrArg (rename _) (congrArg (fun f : ℤ →+* K => map f (table (Fin v) k s ν))
    (Subsingleton.elim ..))

/-- The §9 input for every integral polynomial supplied by a genuine degree-component
border approximation, over the algebraic closure of the original field. -/
theorem numbered_table_closure_of_borderApprox {F : Type*} [Field F] (v k s : ℕ)
    (p : MvPolynomial (Fin v) ℤ)
    (hp : BorderApprox (k+1) s (map (Int.castRingHom F) p)) :
    Int.castRingHom (AlgebraicClosure F) ∘ coeffVector (k+1) p ∈ imageClosure
      (polynomialImage (numberedTable (AlgebraicClosure F) v k s)) := by
  rw [numberedTable_image]
  exact tableClosure_of_borderApprox_int p k s hp

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchAffineRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I K T L : Type*} [Field K] [Field T] [Field L] [Algebra K T] [Algebra K L]
  [Algebra T L] [IsScalarTower K T L] {m d : ℕ}

/-- A linear graph slice gives an affine numerator of degree at most `d + 1`. -/
theorem affineSlice_degree (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (row : MvPolynomial (Option (Fin m) ⊕ I) K) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (hr : row.totalDegree ≤ 1) : (affineSlice Y k row).totalDegree ≤ d+1 := by
  have hd := (affineChart_degrees (K := K) k).1
  have hn (j) : (affineGraphNums Y k j).totalDegree ≤ d+1 := by
    cases j with
    | inl l => exact (affineChart_degrees (K := K) l).1.trans (by omega)
    | inr i => exact (totalDegree_mul ..).trans (Nat.add_le_add (hY i) hd)
  simpa only [affineSlice, one_mul] using clearedSubstitution_degree (affineChartDen k)
    (affineGraphNums Y k) (hd.trans (by omega)) hn row hr

private theorem mapDegree (p : MvPolynomial I K) :
    (map (algebraMap K T) p).totalDegree = p.totalDegree := by
  simp only [totalDegree, support_map_of_injective _ (algebraMap K T).injective]

/-- Select the finite advice-field target for the specified degree-one graph rows. -/
theorem choose_affine_slice_target (E₀ : Type*) [Field E₀] [Fintype E₀] [Algebra E₀ K] [IsAlgClosed K]
    [Infinite T] [Algebra (Polynomial K) T] [IsScalarTower K (Polynomial K) T]
    [IsFractionRing (Polynomial K) T] (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (hY : ∀ i, (Y i).totalDegree ≤ d) (D : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K)
    (hD : ∀ i, (D i).totalDegree ≤ 1) :
    let t := algebraMap (Polynomial K) T Polynomial.X
    let A := fun i => map (algebraMap K T) (affineSlice Y k (D i))
    let s := m*(2*(d+1))
    ∃ E : IntermediateField E₀ K, Finite E ∧ Nat.card E ≤ Fintype.card E₀ * max (displacementDegree m d (d+1)) 1 ∧
      ∃ (v : Fin m → E) (f : MvPolynomial (Fin m) T), eval (fun i => algebraMap K T (v i : K)) f ≠ 0 ∧
        ∃ q : MvPolynomial (Option (Fin m) ⊕ I) T,
          graphChartMap (fun i => map (algebraMap K T) (Y i)) k
            (aeval (displacementMap k t D) f - affineChartException k t A s * q) = 0 := by
  let t := algebraMap (Polynomial K) T Polynomial.X
  have hψ (i) : (displacementMap k t D i).totalDegree ≤ 1 := by
    apply (totalDegree_add ..).trans (max_le (by simp) _)
    exact (totalDegree_mul ..).trans (by simpa only [totalDegree_C, zero_add, mapDegree] using hD i)
  exact exists_good_affine_target E₀ (fun i => map (algebraMap K T) (Y i)) k
    (fun i => (mapDegree (T := T) _).trans_le (hY i)) (fun i => affineSlice Y k (D i))
    (by omega) (fun i => affineSlice_degree Y k _ hY (hD i)) (displacementMap k t D) hψ

private theorem aeval_map_tower {σ : Type*} (x : σ → L) (p : MvPolynomial σ K) :
    aeval x (map (algebraMap K T) p) = aeval x p := by
  rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq K T L]
  rfl

private theorem root_finite_chart (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (φ : ChartRing Y k →ₐ[K] L) (hk : homogeneousParameters (Fin m) K k ≠ 0)
    (hd : φ (chartRatio Y k none) ≠ 0) :
    let z := Sum.elim (fun j => φ (chartRatio Y k j)) (fun i => φ (chartOutput Y k i))
    let x := chartParameters Y k φ
    ∀ j, z j * aeval x (affineChartDen (K := K) k) = aeval x (affineGraphNums Y k j) := by
  intro z x
  have hgen : chartRatio Y k k = 1 := by
    apply Subtype.ext
    change aeval (graphValues Y k) (X (.inl k)) = 1
    rw [aeval_X]; exact div_self hk
  have hkey : z (.inl k) = 1 := by change φ (chartRatio Y k k) = 1; rw [hgen, map_one]
  have hx (i) : z (.inl (some i)) / z (.inl none) = x i := rfl
  have hden : aeval x (affineChartDen (K := K) k) = (z (.inl none))⁻¹ := by
    cases k with
    | none => simp [affineChartDen, hkey]
    | some j => rw [affineChartDen, Option.elim_some, aeval_X, ← hx, hkey, one_div]
  intro j
  cases j with
  | inl j =>
    rw [hden]
    cases j with
    | none => exact (mul_inv_cancel₀ hd).trans (map_one _).symm
    | some j => simpa only [affineGraphNums, Sum.elim_inl, affineChartDen, Option.elim_some,
        aeval_X, ← div_eq_mul_inv] using hx j
  | inr i =>
    change φ (chartOutput Y k i) * _ = aeval x (Y i * affineChartDen k)
    rw [map_mul, chartOutput_specializes Y k φ hd i]

/-- At every generic component root of the graph deformation the affine row equations
vanish and their actual Jacobian is invertible. -/
theorem affine_slice_component_root [Infinite K] (Y : I → MvPolynomial (Fin m) K)
    (k : Option (Fin m)) (hk : homogeneousParameters (Fin m) K k ≠ 0)
    (D : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K) (hD : ∀ i, (D i).totalDegree ≤ 1)
    (hY : ∀ i, (Y i).totalDegree ≤ d) (t : T) (ht : t ≠ 0)
    (v : Fin m → T) (f : MvPolynomial (Fin m) T) (hv : eval v f ≠ 0)
    (q : MvPolynomial (Option (Fin m) ⊕ I) T)
    (he : graphChartMap (fun i => map (algebraMap K T) (Y i)) k
      (aeval (displacementMap k t D) f -
        affineChartException k t (fun i => map (algebraMap K T) (affineSlice Y k (D i))) (m*(2*(d+1))) * q) = 0)
    (φ : ChartRing Y k →ₐ[K] L)
    (hroot : ∀ i, φ ((graphChartAlgHom Y k).rangeRestrict (D i)) +
      algebraMap T L t * (φ (chartRatio Y k (chartIndex k i)) - algebraMap T L (v i)) = 0) :
    φ (chartRatio Y k none) ≠ 0 ∧
      let x := chartParameters Y k φ
      let A := fun i => map (algebraMap K T) (affineSlice Y k (D i))
      (∀ i, aeval x (affineRow k t A v i) = 0) ∧
      (Matrix.of fun i j => aeval x (pderiv j (affineRow k t A v i))).det ≠ 0 := by
  let z := Sum.elim (fun j => φ (chartRatio Y k j)) (fun i => φ (chartOutput Y k i))
  let x := chartParameters Y k φ
  let A (i) := map (algebraMap K T) (affineSlice Y k (D i))
  have hmap : aeval (R := K) z = φ.comp (graphChartAlgHom Y k).rangeRestrict := by
    ext j
    rw [aeval_X, AlgHom.comp_apply]
    cases j <;> rfl
  have hz : RingHom.ker (graphChartMap Y k) ≤ RingHom.ker (aeval (R := K) z).toRingHom := by
    intro p hp
    change aeval z p = 0
    rw [hmap, AlgHom.comp_apply]
    have h : (graphChartAlgHom Y k).rangeRestrict p = 0 := by
      apply Subtype.ext
      change (graphChartAlgHom Y k).toRingHom p = 0
      rwa [graphChartAlgHom_toRingHom]
    rw [h, map_zero]
  have hr (i) : aeval z (D i) + algebraMap T L t * (z (.inl (chartIndex k i)) - algebraMap T L (v i)) = 0 := by
    rw [hmap, AlgHom.comp_apply]
    exact hroot i
  have hψ (i) : aeval z (displacementMap k t D i) = algebraMap T L (v i) := by
    simp only [displacementMap, map_add, map_mul, aeval_X, aeval_C, map_inv₀, aeval_map_tower]
    have hn := (map_ne_zero_iff (algebraMap T L) (algebraMap T L).injective).mpr ht
    field_simp [hn]
    linear_combination hr i
  have hJ := affineDisplacementJacobian_degree k t A (d := d+1) (by omega)
    (fun i => (mapDegree (T := T) _).trans_le (affineSlice_degree Y k _ hY (hD i)))
  obtain ⟨hd, hreg⟩ := good_affine_target_nonsingular Y k t A _ hJ _ f q he z hz v hv hψ
  have hchart := root_finite_chart Y k φ hk hd
  have ha (i) : aeval x (affineSlice Y k (D i)) = aeval z (D i) * aeval x (affineChartDen (K := K) k) := by
    rw [affineSlice, eval_clearedSubstitution x z _ _ hchart _ (hD i), pow_one]
  have hu (i) : z (.inl (chartIndex k i)) * aeval x (affineChartDen (K := K) k) =
      aeval x (affineChartDen (K := K) (chartIndex k i)) := hchart (.inl (chartIndex k i))
  have hconstant (j) : aeval (R := T) x (affineChartDen j) = aeval (R := K) x (affineChartDen j) := by
    cases j <;> simp [affineChartDen]
  have roots (i) : aeval x (affineRow k t A v i) = 0 := by
    simp only [affineRow, map_sub, map_add, map_mul, aeval_C, A, aeval_map_tower, ha, hconstant]
    change _ + _ * aeval (R := T) x (affineChartDen (chartIndex k i)) - _ = 0
    rw [hconstant, ← hu]
    linear_combination aeval x (affineChartDen (K := K) k) * hr i
  exact ⟨hd, roots, hreg roots⟩

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchAffineDescent
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I σ K T : Type*} [Field K] [Field T] {m d : ℕ}

/-- Clearing chart numerators is compatible with every field embedding, at the same
prescribed denominator exponent. -/
theorem map_clearedSubstitution (f : K →+* T) (den : MvPolynomial σ K) (num : I → MvPolynomial σ K)
    (e : ℕ) (p : MvPolynomial I K) :
    map f (clearedSubstitution den num e p) =
      clearedSubstitution (map f den) (fun i => map f (num i)) e (map f p) := by
  classical
  simp only [clearedSubstitution, map_sum, map_mul, map_pow, Finsupp.prod, map_prod, map_C,
    support_map_of_injective p f.injective, coeff_map]

/-- Every advice-field affine row numerator maps to the identical numerator over the
ambient constants. -/
theorem map_affineSlice (f : K →+* T) (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (row : MvPolynomial (Option (Fin m) ⊕ I) K) :
    map f (affineSlice Y k row) = affineSlice (fun i => map f (Y i)) k (map f row) := by
  have hd (j : Option (Fin m)) : map f (affineChartDen j) = affineChartDen j := by
    cases j <;> simp [affineChartDen]
  have hn (j) : map f (affineGraphNums Y k j) = affineGraphNums (fun i => map f (Y i)) k j := by
    cases j <;> simp [affineGraphNums, hd]
  rw [affineSlice, map_clearedSubstitution, hd, funext hn]
  rfl

/-- The bivariate parameter system has total degree at most `d + 2` in the original
affine parameters and `t`, including on the chart boundary. -/
theorem affineEquation_degree (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (hY : ∀ i, (Y i).totalDegree ≤ d) (D : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K)
    (hD : ∀ i, (D i).totalDegree ≤ 1) (v : Fin m → K) (i : Fin m) :
    (affineEquation Y k D v i).totalDegree ≤ d+2 := by
  obtain ⟨hd, hn⟩ := affineChart_degrees (K := K) k
  have hrow := affineSlice_degree Y k (D i) hY (hD i)
  have hlin : (affineChartNum k i - C (v i) * affineChartDen k).totalDegree ≤ 1 := by
    apply (totalDegree_sub ..).trans (max_le (hn i) _)
    exact (totalDegree_mul ..).trans (by simpa using hd)
  apply (totalDegree_add ..).trans
  apply max_le
  · exact (totalDegree_rename_le ..).trans (hrow.trans (by omega))
  · exact (totalDegree_mul ..).trans (Nat.add_le_add (totalDegree_X none).le
      ((totalDegree_rename_le ..).trans hlin) |>.trans (by omega))

/-- Mapping the coefficient field of the full equation gives the equation built after
extending every table entry, slice and target. -/
theorem map_affineEquation (f : K →+* T) (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (D : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K) (v : Fin m → K) (i : Fin m) :
    map f (affineEquation Y k D v i) = affineEquation (fun i => map f (Y i)) k
      (fun j => map f (D j)) (f ∘ v) i := by
  have hd (j : Option (Fin m)) : map f (affineChartDen j) = affineChartDen j := by
    cases j <;> simp [affineChartDen]
  have hn (j) : map f (affineChartNum k j) = affineChartNum k j := hd (chartIndex k j)
  simp only [affineEquation, map_add, map_mul, map_X, map_rename, map_sub, map_C, map_affineSlice,
    Function.comp_apply, hd, hn]

/-- Replacing the distinguished polynomial variable by the generic field parameter
recovers the cleared row used to prove nonsingularity. -/
theorem specialize_affineEquation (f : K →+* T) (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (D : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K) (v : Fin m → K) (i : Fin m) (t : T) :
    eval₂Hom (C.comp f) (fun o : Option (Fin m) => o.elim (C t) X) (affineEquation Y k D v i) =
      affineRow k t (fun j => map f (affineSlice Y k (D j))) (f ∘ v) i := by
  have ev (p : MvPolynomial (Fin m) K) :
      eval₂Hom (C.comp f) (fun o : Option (Fin m) => o.elim (C t) X) (rename some p) = map f p := by
    rw [coe_eval₂Hom, eval₂_rename]
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp => simp [hp]
  have hd (j : Option (Fin m)) : map f (affineChartDen j) = affineChartDen j := by
    cases j <;> simp [affineChartDen]
  have hn (j) : map f (affineChartNum k j) = affineChartNum k j := hd (chartIndex k j)
  simp only [affineEquation, map_add, map_mul, ev, eval₂Hom_X', Option.elim_none, map_sub,
    map_C, affineRow, Function.comp_apply, hd, hn]
  ring

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchFieldEmbedding
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- The rational-function embedding acts on polynomials by ordinary coefficient extension. -/
theorem deformationMap_polynomial {E K : Type*} [Field E] [Field K] (f : E →+* K) (p : Polynomial E) :
    deformationMap f (algebraMap (Polynomial E) _ p) =
      algebraMap (Polynomial K) (DeformationField K) (p.map f) := by
  unfold deformationMap
  rw [IsFractionRing.lift_algebraMap]
  rfl

/-- The rational-function embedding agrees with the chosen embedding of constant fields. -/
theorem deformationMap_constant {E K : Type*} [Field E] [Field K] (f : E →+* K) (c : E) :
    deformationMap f (algebraMap E (DeformationField E) c) =
      algebraMap K (DeformationField K) (f c) := by
  rw [IsScalarTower.algebraMap_apply E (Polynomial E) (DeformationField E),
    deformationMap_polynomial, IsScalarTower.algebraMap_apply K (Polynomial K) (DeformationField K)]
  simp

/-- Mapping a generic row from `E(t)` to `K(t)` gives the identical row formed over `K`. -/
theorem genericRow_map {σ E K : Type*} [Field E] [Field K] (f : E →+* K)
    (p : MvPolynomial (Option σ) E) :
    map (deformationMap f) (genericRow p) = genericRow (map f p) := by
  have e : (map (σ := σ) (deformationMap f)).comp genericRow =
      genericRow.comp (map (σ := Option σ) f) := by
    apply ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, genericRow, eval₂Hom_C, map_C, deformationMap_constant]
    · intro i
      cases i <;> simp [genericRow, deformationMap_polynomial]
  exact RingHom.congr_fun e p

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveGeometric
section

namespace OAI
namespace Computability
namespace BorderVNP

universe u

namespace Branch

open MvPolynomial

variable {K : Type u} [Field K] {I : Type*} {h d : ℕ}

private theorem branch_on_component {A L : Type u} [CommRing A] [Field L]
    [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
    [Algebra (Polynomial K) A] [Algebra (Polynomial K) L] [IsScalarTower (Polynomial K) A L]
    [Algebra (FractionRing (Polynomial K)) L] [IsScalarTower K (FractionRing (Polynomial K)) L]
    [IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) L]
    [Infinite K] (Y : I → MvPolynomial (Fin h) K) (k : Option (Fin h))
    (hk : homogeneousParameters (Fin h) K k ≠ 0)
    (D : Fin h → MvPolynomial (Option (Fin h) ⊕ I) K) (hD : ∀ i, (D i).totalDegree ≤ 1)
    (hY : ∀ i, (Y i).totalDegree ≤ d)
    (t : FractionRing (Polynomial K)) (ht : t = algebraMap (Polynomial K) _ Polynomial.X)
    (v : Fin h → K) (f : MvPolynomial (Fin h) (FractionRing (Polynomial K)))
    (hv : eval (algebraMap K _ ∘ v) f ≠ 0)
    (q : MvPolynomial (Option (Fin h) ⊕ I) (FractionRing (Polynomial K)))
    (he : graphChartMap (fun i => map (algebraMap K (FractionRing (Polynomial K))) (Y i)) k
      (aeval (displacementMap k t D) f - affineChartException k t
        (fun i => map (algebraMap K _) (affineSlice Y k (D i))) (h*(2*(d+1))) * q) = 0)
    (π : Polynomial (ChartRing Y k) →ₐ[K] A) (hπ : Function.Surjective π)
    (hparam : π Polynomial.X = algebraMap (Polynomial K) A Polynomial.X)
    (hdeform : ∀ i, π (Polynomial.C ((graphChartAlgHom Y k).rangeRestrict (D i)) + Polynomial.X *
      Polynomial.C (chartRatio Y k (chartIndex k i) - algebraMap K _ (v i))) = 0)
    (point : A →ₐ[K] K) (c : I → K) (hzero : point (π Polynomial.X) = 0)
    (hc : ∀ i, point (π (Polynomial.C (chartOutput Y k i))) = c i) :
    Nonempty (GeometricBranch Y c (affineRow k t
      (fun i => map (algebraMap K _) (affineSlice Y k (D i))) (algebraMap K _ ∘ v))) := by
  let T := FractionRing (Polynomial K)
  let φ := (IsScalarTower.toAlgHom K A L).comp (π.comp (IsScalarTower.toAlgHom K
    (ChartRing Y k) (Polynomial (ChartRing Y k))))
  have hφ (r : ChartRing Y k) : φ r = algebraMap A L (π (Polynomial.C r)) := rfl
  have t_nonzero : t ≠ 0 := by
    rw [ht]
    intro h0
    exact Polynomial.X_ne_zero ((IsFractionRing.injective (Polynomial K) T)
      (h0.trans (map_zero _).symm))
  have hline : algebraMap A L (π Polynomial.X) = algebraMap T L t := by
    rw [hparam, ht, ← IsScalarTower.algebraMap_apply (Polynomial K) A L,
      ← IsScalarTower.algebraMap_apply (Polynomial K) T L]
  have hroot (i : Fin h) : φ ((graphChartAlgHom Y k).rangeRestrict (D i)) + algebraMap T L t *
      (φ (chartRatio Y k (chartIndex k i)) - algebraMap T L ((algebraMap K T ∘ v) i)) = 0 := by
    have eq := congrArg (algebraMap A L) (hdeform i)
    simp only [map_add, map_mul, map_zero] at eq
    rw [← hφ, ← hφ, map_sub, AlgHom.commutes, hline] at eq
    simpa only [Function.comp_apply, ← IsScalarTower.algebraMap_apply K T L] using eq
  obtain ⟨hd, hg, hJ⟩ := affine_slice_component_root Y k hk D hD hY t t_nonzero
    (algebraMap K T ∘ v) f hv q he φ hroot
  have hgen := chart_generates_component Y k hk π hπ φ hφ hd ⟨t, hline⟩
  obtain ⟨hfin, hsep⟩ := finite_separable_of_nonsingular_system _ _ hgen hg hJ
  obtain ⟨V, hdis, reg, hz, res⟩ := chart_place_realizes_outputs Y k hk π hπ hparam φ hφ hd
    point c hzero hc _ hg hJ
  refine ⟨⟨L, chartParameters Y k φ, hgen, hfin, hsep, hg, hJ, V, hdis, fun p => ?_, ?_, res⟩⟩
  · rw [← IsScalarTower.algebraMap_apply (Polynomial K) T L]
    exact reg p
  · rwa [← IsScalarTower.algebraMap_apply (Polynomial K) T L]

private theorem use_chart_component {S : Type u} [CommRing S] [Algebra K S]
    (δ : Fin h → Polynomial S) (χ : S →ₐ[K] K)
    (P : Ideal (Polynomial S)) [P.IsPrime] (hmem : ∀ i, δ i ∈ P)
    (hthrough : P ≤ RingHom.ker (Polynomial.aevalTower χ 0))
    (ha : Function.Injective (Polynomial.aeval (R := K)
      (Ideal.Quotient.mk (R := Polynomial S) P Polynomial.X)))
    {claim : Prop}
    (finish : ∀ (A L : Type u) [CommRing A] [Field L] [Algebra K A] [Algebra K L]
      [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
      [Algebra (Polynomial K) A] [Algebra (Polynomial K) L] [IsScalarTower (Polynomial K) A L]
      [Algebra (FractionRing (Polynomial K)) L] [IsScalarTower K (FractionRing (Polynomial K)) L]
      [IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) L]
      (π : Polynomial S →ₐ[K] A), Function.Surjective π →
        π Polynomial.X = algebraMap (Polynomial K) A Polynomial.X →
        (∀ i, π (δ i) = 0) → ∀ point : A →ₐ[K] K, point (π Polynomial.X) = 0 →
          (∀ r : S, point (π (Polynomial.C r)) = χ r) → claim) : claim := by
  let A := ComponentRing (A := Polynomial S) P
  let π : Polynomial S →ₐ[K] A := Ideal.Quotient.mkₐ (A := Polynomial S) K P
  let a : A := π Polynomial.X
  let := (Polynomial.aeval (R := K) a).toRingHom.toAlgebra
  let := (Decision.parameterFractionMap K a ha).toAlgebra
  obtain ⟨hline, hfrac, hbase, _, ht⟩ := component_scalar_towers K a ha
  obtain ⟨point, hzero, hs⟩ := special_point_on_component χ P hthrough
  exact finish A (FractionRing A) π (Ideal.Quotient.mkₐ_surjective K P) ht
    (fun i => Ideal.Quotient.eq_zero_iff_mem.mpr (hmem i)) point hzero hs

set_option maxHeartbeats 500000 in
/-- A finite weighted special fiber and a displacement target avoiding the
exceptional polynomial produce a discrete, finite separable branch through
the retained point with all the prescribed output residues. -/
theorem geometric_branch_of_finite_slice [IsAlgClosed K] [Finite I]
    (Y : I → MvPolynomial (Fin h) K) (k : Option (Fin h))
    (hk : homogeneousParameters (Fin h) K k ≠ 0)
    (D : Fin h → MvPolynomial (Option (Fin h) ⊕ I) K) (hD : ∀ i, (D i).totalDegree ≤ 1)
    (hY : ∀ i, (Y i).totalDegree ≤ d)
    (finite : {x ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) |
      ∀ i, eval x (D i) = 0}.Finite)
    (z : Option (Fin h) → K) (c : I → K)
    (retained : Sum.elim z c ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)))
    (cuts : ∀ i, eval (Sum.elim z c) (D i) = 0)
    (v : Fin h → K) (f : MvPolynomial (Fin h) (FractionRing (Polynomial K)))
    (hv : eval (algebraMap K _ ∘ v) f ≠ 0)
    (q : MvPolynomial (Option (Fin h) ⊕ I) (FractionRing (Polynomial K))) :
    let T := FractionRing (Polynomial K)
    let t := algebraMap (Polynomial K) T Polynomial.X
    let A := fun i => map (algebraMap K T) (affineSlice Y k (D i))
    graphChartMap (fun i => map (algebraMap K T) (Y i)) k
      (aeval (displacementMap k t D) f - affineChartException k t A (h*(2*(d+1))) * q) = 0 →
    Nonempty (GeometricBranch Y c (affineRow k t A (algebraMap K T ∘ v))) := by
  classical
  intro T t _ he
  let S : Type u := ChartRing Y k
  let ρ : MvPolynomial (Option (Fin h) ⊕ I) K →ₐ[K] S := (graphChartAlgHom Y k).rangeRestrict
  let δ (i : Fin h) := Polynomial.C (ρ (D i)) + Polynomial.X *
    Polynomial.C (chartRatio Y k (chartIndex k i) - algebraMap K S (v i))
  let eqns := Finset.univ.image δ
  have eqs : (eqns : Set _) = Set.range δ := by simp [eqns]
  obtain ⟨χ, hχr, hχo⟩ := graph_point_character Y k z c retained
  have ev : χ.comp ρ = aeval (R := K) (Sum.elim z c) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X]
    cases i with
    | inl j => exact hχr j
    | inr j => exact hχo j
  have hcut (i : Fin h) : χ (ρ (D i)) = 0 := by
    change (χ.comp ρ) (D i) = 0
    rw [ev]
    exact cuts i
  have ker : RingHom.ker ρ.toRingHom = RingHom.ker (graphChartMap Y k) :=
    (AlgHom.ker_rangeRestrict (graphChartAlgHom Y k)).trans (congrArg RingHom.ker
      (graphChartAlgHom_toRingHom Y k))
  let m := RingHom.ker (Polynomial.aevalTower χ 0)
  have : m.IsMaximal := RingHom.ker_isMaximal_of_surjective (Polynomial.aevalTower χ 0)
    fun r => ⟨algebraMap K _ r, (Polynomial.aevalTower χ 0).commutes r⟩
  have isolated : m ∈ (Ideal.span (eqns : Set _) ⊔ Ideal.span {Polynomial.X}).minimalPrimes := by
    rw [eqs]
    refine isolated_point_of_finite_fiber ρ.toRingHom (graphChartAlgHom Y k).rangeRestrict_surjective
      D δ (fun i => by simp [δ]) ?_ χ hcut
    rwa [ker]
  have count : eqns.card ≤ Nat.card (Fin h) := by
    simpa only [Finset.card_univ, Nat.card_eq_fintype_card] using (Finset.card_image_le
      (f := δ) (s := Finset.univ))
  obtain ⟨P, hP, hPm, _, hdom⟩ := exists_chart_curve Y k hk eqns count m isolated
  have : P.IsPrime := hP.isPrime
  apply use_chart_component (S := S) δ χ P (fun i => hP.le (Ideal.subset_span
    (eqs ▸ Set.mem_range_self i))) hPm.le hdom
  intro A L _ _ _ _ _ _ _ _ _ _ _ _ _ π hπ ht eqn point hzero hs
  exact branch_on_component (A := A) (L := L) Y k hk D hD hY t rfl v f hv q he
    π hπ ht eqn point c hzero (fun i => (hs _).trans (hχo i))

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchAdviceBits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open VPVNP VPVNP.RadicalCertificate

private theorem clog_max {f g : ℕ → ℕ}
    (hf : PolynomiallyBounded (fun m ↦ Nat.clog 2 (f m)))
    (hg : PolynomiallyBounded (fun m ↦ Nat.clog 2 (g m))) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (max (f m) (g m))) :=
  (PolynomiallyBounded.clog_add hf hg).of_le fun m ↦ Nat.clog_mono_right _ (by omega)

private theorem perron_clog {h d : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (hd : PolynomiallyBounded (fun m ↦ Nat.clog 2 (d m))) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (perronSimplexBound (h m) (d m))) := by
  let c := fun k ↦ (PolynomiallyBounded.const k).clog
  exact PolynomiallyBounded.clog_mul (c 2) (PolynomiallyBounded.clog_pow
    (PolynomiallyBounded.clog_mul (c 2) (PolynomiallyBounded.clog_add hd (c 1))) hh)

private theorem fiber_pin_clog {h d : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (hd : PolynomiallyBounded (fun m ↦ Nat.clog 2 (d m))) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (fiberPinBound (h m) (d m))) := by
  let c := PolynomiallyBounded.const
  have hH := PolynomiallyBounded.clog_pow (PolynomiallyBounded.clog_mul (c 2).clog hd)
    ((c 4).mul (hh.add (c 2)))
  exact PolynomiallyBounded.clog_mul (c 2).clog (PolynomiallyBounded.clog_pow
    (PolynomiallyBounded.clog_add (PolynomiallyBounded.clog_add hH hd) (c 1).clog) hh)

private theorem mixture_clog {h d B n : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (hd : PolynomiallyBounded d) (hB : PolynomiallyBounded (fun m ↦ Nat.clog 2 (B m)))
    (hn : PolynomiallyBounded (fun m ↦ Nat.clog 2 (n m))) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (mixtureBound (h m) (B m) (n m) (d m))) := by
  let c := PolynomiallyBounded.const
  have hrad := PolynomiallyBounded.clog_pow (PolynomiallyBounded.clog_mul
    (clog_max hB (c 1).clog) (((hh.add (c 1)).mul hd).add (c 1)).clog) hh
  exact PolynomiallyBounded.clog_mul (PolynomiallyBounded.clog_mul hB hn)
    (PolynomiallyBounded.clog_mul (hh.add (c 1)).clog hrad)

/-- The finite constant grid for all fiber cuts has polynomial bit length, even with
exponentially many output coordinates and exponentially large slice exponents. -/
theorem sliceGridBound_clog {h d B n : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (hd : PolynomiallyBounded d) (hB : PolynomiallyBounded (fun m ↦ Nat.clog 2 (B m)))
    (hn : PolynomiallyBounded (fun m ↦ Nat.clog 2 (n m))) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (sliceGridBound (h m) (d m) (B m) (n m))) := by
  let c := PolynomiallyBounded.const
  have hgeom := clog_max (c 3).clog (PolynomiallyBounded.clog_mul (c 2).clog
    (perron_clog (hh.add (c 2)) (hd.add (c 3)).clog))
  exact clog_max (fiber_pin_clog (hh.add (c 1)) hgeom) (mixture_clog hh (hd.add (c 1))
    (PolynomiallyBounded.clog_add (PolynomiallyBounded.clog_add hB hh.clog) (c 1).clog)
    (PolynomiallyBounded.clog_add (hh.add (c 1)).clog hn))

/-- The exceptional polynomial in the generic displacement variables has singly
exponential degree, measured in the same size parameter as the grid for the fiber. -/
theorem displacementDegree_clog {h d r : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (hd : PolynomiallyBounded d) (hr : PolynomiallyBounded r) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (displacementDegree (h m) (d m) (r m))) := by
  let c := PolynomiallyBounded.const
  exact perron_clog (hh.add (c 1))
    ((((hh.mul ((c 2).mul hr)).add (c 1)).mul (hd.add (c 1))).add (c 1)).clog

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchAdviceBitsTable
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open VPVNP

private theorem digit_le_of_degree {k n : ℕ} (ν : DegreeMonomial (Fin k) n) (i : Fin k) :
    ν.val i ≤ n := (Finsupp.le_degree i ν.val).trans ν.prop.le

/-- The number of formal coefficient coordinates is bounded by the full digit box. -/
theorem card_degreeMonomial_le (k n : ℕ) :
    Nat.card (DegreeMonomial (Fin k) n) ≤ (n+1)^k := by
  let enc (ν : DegreeMonomial (Fin k) n) (i : Fin k) : Fin (n+1) := ⟨ν.val i, Nat.lt_succ_of_le (digit_le_of_degree ν i)⟩
  have hinj : Function.Injective enc := fun x y eq ↦ Subtype.ext <| Finsupp.ext fun i ↦
    congrArg Fin.val (congrFun eq i)
  simpa only [Nat.card_eq_fintype_card (α := Fin k → Fin (n+1)), Fintype.card_fun, Fintype.card_fin]
    using Nat.card_le_card_of_injective enc hinj

/-- The slice coefficients occupy distinct slots, also at length zero. -/
theorem pairedDegreeExponent_injective (n : ℕ) : Function.Injective (pairedDegreeExponent n) := by
  cases n with
  | zero =>
    intro x y _
    apply Subtype.ext
    apply Finsupp.ext
    exact fun i ↦ Fin.elim0 (i.cast (by decide))
  | succ n =>
    intro x y eq
    exact Subtype.ext (DFunLike.coe_injective (digitExponent_inj (by omega)
      (fun i ↦ Nat.lt_succ_of_le (digit_le_of_degree x i))
      (fun i ↦ Nat.lt_succ_of_le (digit_le_of_degree y i)) eq))

/-- All original coefficient slots are below the first hyperplane exponent. -/
theorem pairedDegreeExponent_lt (n : ℕ) (ν : DegreeMonomial (Fin (2*n)) n) :
    pairedDegreeExponent n ν < (n+1)^(2*n) := by
  cases n with
  | zero => simp [pairedDegreeExponent, digitExponent]
  | succ n => exact digitExponent_lt (by omega) (fun i ↦ Nat.lt_succ_of_le (digit_le_of_degree ν i))

/-- The table has polynomially many labels in the length and gate budget. -/
theorem pairedTableParameters_le (n s : ℕ) :
    pairedTableParameters n s ≤ (2*n+s+1)*(2*n) + n^2*(2*n+s+1)^3 := by
  cases n with
  | zero => simp [pairedTableParameters, ParseTable.State]
  | succ n =>
    simpa [pairedTableParameters] using ParseTable.parameter_count_le (Fin (2*(n+1))) n s

/-- The parameter count remains polynomial when both `n` and `s` are measured against `M`. -/
theorem pairedTableParameters_polynomial {n s : ℕ → ℕ} (hn : PolynomiallyBounded n)
    (hs : PolynomiallyBounded s) : PolynomiallyBounded (fun m ↦ pairedTableParameters (n m) (s m)) := by
  let c := PolynomiallyBounded.const
  have vars := (c 2).mul hn
  have states := (vars.add hs).add (c 1)
  exact ((states.mul vars).add ((hn.pow 2).mul (states.pow 3))).of_le fun m ↦ pairedTableParameters_le ..

/-- Actual simultaneous grid and displacement degree bounds for the paired table. -/
theorem pairedTable_choice_bits {n s : ℕ → ℕ} (hn : PolynomiallyBounded n) (hs : PolynomiallyBounded s) :
    let h := fun m ↦ pairedTableParameters (n m) (s m)
    let d := fun m ↦ 2 * n m - 1
    let B := fun m ↦ (n m + 1) ^ (2 * n m)
    let N := fun m ↦ Nat.card (DegreeMonomial (Fin (2 * n m)) (n m))
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (sliceGridBound (h m) (d m) (B m) (N m))) ∧
      PolynomiallyBounded (fun m ↦ Nat.clog 2 (displacementDegree (h m) (d m) (d m + 1))) := by
  let c := PolynomiallyBounded.const
  let vars := fun m ↦ 2 * n m
  have hv : PolynomiallyBounded vars := (c 2).mul hn
  have hd : PolynomiallyBounded (fun m ↦ 2 * n m - 1) := hv.of_le fun _ ↦ Nat.sub_le ..
  have hB := PolynomiallyBounded.clog_pow (hn.add (c 1)).clog hv
  have hh := pairedTableParameters_polynomial hn hs
  exact ⟨sliceGridBound_clog hh hd hB (hB.of_le fun m ↦ Nat.clog_mono_right _ (card_degreeMonomial_le ..)),
    displacementDegree_clog hh hd (hd.add (c 1))⟩

/-- One pair of constants works simultaneously for every length and gate budget below
`M`. They are chosen before the circuit, its size, its field, or its characteristic. -/
theorem uniform_paired_choice_bits :
    ∃ A c : ℕ, ∀ M n s : ℕ, n ≤ M → s ≤ M → pairedChoiceBitBudget n s ≤ A*(M+1)^c := by
  let budget (M : ℕ) (u : Fin (M+1) × Fin (M+1)) := pairedChoiceBitBudget u.1.val u.2.val
  have hmax (M : ℕ) := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (budget M)
  choose u _ hu using hmax
  have h₁ := PolynomiallyBounded.id.of_le fun M ↦ Nat.le_of_lt_succ (u M).1.isLt
  have h₂ := PolynomiallyBounded.id.of_le fun M ↦ Nat.le_of_lt_succ (u M).2.isLt
  obtain ⟨hgrid, hdisp⟩ := pairedTable_choice_bits h₁ h₂
  obtain ⟨A, c, hbound⟩ := (hgrid.add hdisp).exists_global_bound
  refine ⟨A, c, fun M n s hn hs ↦ ?_⟩
  let z : Fin (M+1) × Fin (M+1) := (⟨n, Nat.lt_succ_of_le hn⟩, ⟨s, Nat.lt_succ_of_le hs⟩)
  exact (Finset.le_sup (f := budget M) (Finset.mem_univ z)).trans ((hu M) ▸ hbound M)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchArithmetic
section

namespace OAI
namespace Computability
namespace BorderVNP

universe u

namespace Branch

open MvPolynomial

/-- Descend the actual simultaneous branch from the ambient constants to its finite
field of equations. The resulting valuation is discrete, has finite residue field,
and specializes all the same outputs. -/
theorem advice_field_branch {E K : Type u} [Field E] [Finite E] [Field K] {I : Type*} {h : ℕ}
    (i : E →+* K) (Y : I → MvPolynomial (Fin h) E) (c : I → E)
    (g : Fin h → MvPolynomial (Fin h) (DeformationField E))
    (M : GeometricBranch (fun j => map i (Y j)) (i ∘ c)
      (fun j => map (deformationMap i) (g j))) :
    ∃ B : GeometricBranch Y c g, Finite (IsLocalRing.ResidueField B.place) := by
  let F := DeformationField E
  let T := DeformationField K
  let emb := (algebraMap T M.L).comp (deformationMap i)
  let : Algebra F M.L := emb.toAlgebra
  have embedPoly (p : Polynomial E) : algebraMap F M.L (algebraMap _ _ p) =
      algebraMap T M.L (algebraMap _ _ (p.map i)) := by
    change emb _ = _
    exact congrArg (algebraMap T M.L) (deformationMap_polynomial i p)
  have coeffs : (algebraMap F M.L).comp (algebraMap E F) = (algebraMap K M.L).comp i := by
    ext e
    change algebraMap T M.L (deformationMap i (algebraMap E F e)) = algebraMap K M.L (i e)
    rw [deformationMap_constant, ← IsScalarTower.algebraMap_apply K T M.L]
  have ev (p : MvPolynomial (Fin h) F) :
      aeval M.x (map (deformationMap i) p) = aeval M.x p := by
    rw [aeval_def, eval₂_map]; rfl
  have hroot (j) : aeval M.x (g j) = 0 := (ev _).symm.trans (M.root j)
  have hJ : (Matrix.of fun j l => aeval M.x (pderiv l (g j))).det ≠ 0 := by
    have eq (j l) : aeval M.x (pderiv l (map (deformationMap i) (g j))) =
        aeval M.x (pderiv l (g j)) := by rw [pderiv_map, ev]
    simpa only [eq] using M.jacobian
  have hv (p : MvPolynomial (Fin h) E) :
      aeval M.x (map (algebraMap E F) p) = aeval M.x (map i p) := by
    rw [aeval_def, aeval_def, eval₂_map, eval₂_map, coeffs]
  obtain ⟨xs, hx, gen, hd, hs, hdisc, hfin, ho⟩ := restricted_branch_over_finite_field
    g M.x hroot hJ M.place (fun p => (embedPoly p) ▸ M.regular (p.map i))
    (by rw [embedPoly]; simpa using M.parameter_zero)
    (fun j => map (algebraMap E F) (Y j)) (algebraMap E F ∘ c) (fun j => by
      rw [hv]
      have e := RingHom.congr_fun coeffs (c j)
      change aeval M.x (map i (Y j)) ∈ M.place ∧
        aeval M.x (map i (Y j)) - (algebraMap F M.L).comp (algebraMap E F) (c j) ∈ M.place.nonunits
      rw [e]
      exact M.outputs j)
  let S := IntermediateField.adjoin F (Set.range M.x)
  let V := M.place.comap S.val.toRingHom
  let : Algebra E S := ((algebraMap F S).comp (algebraMap E F)).toAlgebra
  have tower : IsScalarTower E F S := .of_algebraMap_eq fun _ => rfl
  have ex (p : MvPolynomial (Fin h) F) : S.val (aeval xs p) = aeval M.x p := by
    rw [comp_aeval_apply]; exact congrArg (fun z => aeval z p) hx
  have rootS (j) : aeval xs (g j) = 0 := S.val.injective ((ex _).trans ((hroot j).trans (map_zero _).symm))
  let Jsource :=  Matrix.of fun j l => aeval xs (pderiv l (g j))
  have Jmap : Jsource.map S.val = Matrix.of fun j l => aeval M.x (pderiv l (g j)) := by
    ext j l
    exact ex _
  have hj : Jsource.det ≠ 0 := by
    intro hz
    apply hJ
    rw [← Jmap]
    exact (S.val.map_det Jsource).symm.trans ((congrArg S.val hz).trans (map_zero _))
  have hreg (p : Polynomial E) : algebraMap F S (algebraMap _ _ p) ∈ V := by
    apply ValuationSubring.mem_comap.mpr
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, embedPoly]
    exact M.regular _
  have h0 : algebraMap F S (algebraMap (Polynomial E) F Polynomial.X) ∈ V.nonunits := by
    apply (vanishes_at_comap M.place S.val.toRingHom _).mpr
    change S.val (algebraMap F S _) ∈ M.place.nonunits
    rw [AlgHom.commutes, embedPoly]; simpa using M.parameter_zero
  have out (j) : aeval xs (Y j) ∈ V ∧ aeval xs (Y j) - algebraMap E S (c j) ∈ V.nonunits := by
    have ey : aeval xs (map (algebraMap E F) (Y j)) = aeval xs (Y j) := by
      rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq E F S]; rfl
    rw [IsScalarTower.algebraMap_apply E F S]
    simpa only [ey, Function.comp_apply] using ho j
  let N : GeometricBranch Y c g :=
    { L := S
      x := xs
      generates := gen
      finiteDegree := hd
      separable := hs
      root := rootS
      jacobian := hj
      place := V
      discrete := hdisc
      regular := hreg
      parameter_zero := h0
      outputs := out }
  exact ⟨N, hfin⟩

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchConstruction
section

namespace OAI
namespace Computability
namespace BorderVNP

universe u v

namespace Branch

open MvPolynomial

variable {E₀ : Type v} {K : Type u} [Field E₀] [Fintype E₀] [Field K] [IsAlgClosed K]
  [Algebra E₀ K] {I : Type*} [Fintype I] {h : ℕ}

private theorem map_graphSliceRow {E L : Type*} [Field E] [Field L] (f : E →+* L)
    (c : I → E) (s : Finset (Fin (h+1))) (p : Fin (h+1) → E) (e : I → ℕ) (B : ℕ) (a : E) :
    map f (graphSliceRow c s p e B a) = graphSliceRow (f ∘ c) s (f ∘ p) e B (f a) := by
  simp only [graphSliceRow, map_sum, map_mul, map_C, map_pow]
  apply Finset.sum_congr rfl
  intro j _
  cases j <;> simp [fiberResiduals]

/-- Each full row has total degree at most the table degree plus two. -/
theorem CurveAdvice.equations_degree {E : Type*} [Field E] (advice : CurveAdvice E h)
    (Y : I → MvPolynomial (Fin h) E) (c : I → E) (e : I → ℕ) (d B : ℕ)
    (hd : ∀ i, (Y i).totalDegree ≤ d) (j : Fin h) :
    (advice.equations Y c e B j).totalDegree ≤ d+2 :=
  affineEquation_degree Y advice.chart hd _ (fun _ => graphSliceRow_degree ..) advice.target j

set_option maxHeartbeats 2000000 in
/-- The finite field, bounded equations, geometric branch, arithmetic branch and finite
residue field arise from the full closure hypothesis. Both extension factors are explicit;
the number of field constants stored for the weighted rows is polynomial in the parameter
count. -/
theorem branches_of_imageClosure (Y : I → MvPolynomial (Fin h) E₀) (c : I → E₀)
    (e : I → ℕ) (d B : ℕ) (hh : 0 < h) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (he : Function.Injective e) (hB : ∀ i, e i < B)
    (hc : algebraMap E₀ K ∘ c ∈ imageClosure (Set.range
      (fun x : Fin h → K => fun i => eval x (map (algebraMap E₀ K) (Y i))))) :
    ∃ (E : IntermediateField E₀ K), Finite E ∧
      Nat.card E ≤ Fintype.card E₀ * max (sliceGridBound h d B (Fintype.card I)) 1 *
        max (displacementDegree h d (d+1)) 1 ∧
      ∃ (advice : CurveAdvice E h),
        let YE := fun i => map (algebraMap E₀ E) (Y i)
        let cE := algebraMap E₀ E ∘ c
        let G := advice.equations YE cE e B
        (∀ i, (G i).totalDegree ≤ d+2) ∧
          Nonempty (GeometricBranch (fun i => map E.subtype (YE i)) (E.subtype ∘ cE)
            (fun i => genericRow (map E.subtype (G i)))) ∧
          ∃ branch : GeometricBranch YE cE (fun i => genericRow (G i)),
            Finite (IsLocalRing.ResidueField branch.place) := by
  classical
  let T := DeformationField K
  have : Infinite T := Infinite.of_injective (algebraMap K T) (algebraMap K T).injective
  let t := algebraMap (Polynomial K) T Polynomial.X
  let yK := fun i => map (algebraMap E₀ K) (Y i)
  let cK := algebraMap E₀ K ∘ c
  have hyK (i) : (yK i).totalDegree ≤ d := (Finset.sup_mono (support_map_subset _ _)).trans (hY i)
  obtain ⟨k,E₁,hE₁,hcard₁,hk,s,p,a,hcut,z,hz⟩ := exists_finite_slices yK c e d B hh hyK he hB hc
  let := Fintype.ofFinite E₁
  let D₁ := fun i => graphSliceRow ((algebraMap E₀ E₁) ∘ c) s p e B (a i)
  let D := fun i => map E₁.subtype (D₁ i)
  have hD (i) : (D i).totalDegree ≤ 1 :=
    (Finset.sup_mono (support_map_subset E₁.subtype (D₁ i))).trans
      (graphSliceRow_degree (E := E₁) _ s p e B (a i))
  obtain ⟨E₂,hE₂,hcard₂,v,f,hv,q,heq⟩ := choose_affine_slice_target (T := T) E₁ yK k hyK D hD
  let E := E₂.restrictScalars E₀
  have : Finite E := hE₂
  let vv := E₂.subtype ∘ v
  obtain ⟨M⟩ := geometric_branch_of_finite_slice yK k hk D hD hyK hcut z cK hz.1 hz.2 vv f hv q heq
  let inc : E →+* K := E.subtype
  let inc₁ : E₁ →+* K := E₁.subtype
  let lift : E₁ →+* E := algebraMap E₁ E₂
  let vE : Fin h → E := v
  let advice : CurveAdvice E h := ⟨k,s,lift ∘ p,lift ∘ a,vE⟩
  let yE := fun i => map (algebraMap E₀ E) (Y i)
  let cE := algebraMap E₀ E ∘ c
  let G := advice.equations yE cE e B
  have yi : (fun i => map inc (yE i)) = yK := by
    funext i; rw [show yE i = map (algebraMap E₀ E) (Y i) from rfl, map_map]; rfl
  have ci : inc ∘ cE = cK := rfl
  have di (i) : map inc (graphSliceRow cE s (lift ∘ p) e B (lift (a i))) = D i := by
    change map inc _ = map inc₁ (graphSliceRow ((algebraMap E₀ E₁) ∘ c) s p e B (a i))
    rw [map_graphSliceRow inc, map_graphSliceRow inc₁]
    rfl
  have gi (i) : map (deformationMap inc) (genericRow (G i)) =
      affineRow k t (fun j => map (algebraMap K T) (affineSlice yK k (D j))) (algebraMap K T ∘ vv) i := by
    rw [genericRow_map]
    let D₂ := fun j => graphSliceRow cE s (lift ∘ p) e B (lift (a j))
    change genericRow (map inc (affineEquation yE k D₂ vE i)) = _
    rw [map_affineEquation inc, yi, show (fun j => map inc (D₂ j)) = D from funext di]
    change genericRow (affineEquation yK k D vv i) = _
    exact specialize_affineEquation (algebraMap K T) yK k D vv i t
  have m : GeometricBranch (fun i => map inc (yE i)) (inc ∘ cE)
      (fun i => map (deformationMap inc) (genericRow (G i))) := by
    rw [yi, ci, funext gi]
    exact M
  have geom : GeometricBranch (fun i => map inc (yE i)) (inc ∘ cE)
      (fun i => genericRow (map inc (G i))) := by
    rw [← funext (fun i => genericRow_map inc (G i))]
    exact m
  have hcard : Nat.card E ≤ Fintype.card E₀ * max (sliceGridBound h d B (Fintype.card I)) 1 *
      max (displacementDegree h d (d+1)) 1 := by
    change Nat.card E₂ ≤ _
    rw [Nat.card_eq_fintype_card] at hcard₁
    exact hcard₂.trans (Nat.mul_le_mul_right _ hcard₁)
  exact ⟨E,hE₂,hcard,advice,advice.equations_degree yE cE e d B
    (fun i => (Finset.sup_mono (support_map_subset _ _)).trans (hY i)),
    ⟨geom⟩, advice_field_branch inc yE cE _ m⟩

/-- The finite field, bounded equations, generically nonsingular branch and arithmetic
residue field arise from the full closure hypothesis. Both extension factors are explicit;
the number of field constants stored for the weighted rows is polynomial in the parameter
count. -/
theorem branch_of_imageClosure (Y : I → MvPolynomial (Fin h) E₀) (c : I → E₀)
    (e : I → ℕ) (d B : ℕ) (hh : 0 < h) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (he : Function.Injective e) (hB : ∀ i, e i < B)
    (hc : algebraMap E₀ K ∘ c ∈ imageClosure (Set.range
      (fun x : Fin h → K => fun i => eval x (map (algebraMap E₀ K) (Y i))))) :
    ∃ (E : IntermediateField E₀ K), Finite E ∧
      Nat.card E ≤ Fintype.card E₀ * max (sliceGridBound h d B (Fintype.card I)) 1 *
        max (displacementDegree h d (d+1)) 1 ∧
      ∃ (advice : CurveAdvice E h),
        let YE := fun i => map (algebraMap E₀ E) (Y i)
        let cE := algebraMap E₀ E ∘ c
        let G := advice.equations YE cE e B
        (∀ i, (G i).totalDegree ≤ d+2) ∧
          ∃ branch : GeometricBranch YE cE (fun i => genericRow (G i)),
            Finite (IsLocalRing.ResidueField branch.place) := by
  obtain ⟨E, hE, hcard, advice, hdeg, _, branch⟩ :=
    branches_of_imageClosure Y c e d B hh hY he hB hc
  exact ⟨E, hE, hcard, advice, hdeg, branch⟩

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchTableConstruction
section

namespace OAI
namespace Computability
namespace BorderVNP

universe u v

namespace Branch

open MvPolynomial ParseTable BranchSpecialization

set_option maxHeartbeats 2000000 in
/-- The actual paired table yields one branch over a finite extension of the already
chosen constant field. It realizes every prescribed coefficient in a single discrete
valuation ring, and every affine equation uses the weighted parse-table advice. -/
theorem numbered_branch_of_tableClosure (E₀ : Type v) (K : Type u) [Field E₀] [Fintype E₀]
    [Field K] [IsAlgClosed K] [Algebra E₀ K] (k s : ℕ) (p : MvPolynomial (Fin (2*(k+1))) ℤ)
    (hc : Int.castRingHom K ∘ coeffVector (k+1) p ∈ imageClosure
      (polynomialImage (numberedTable K (2*(k+1)) k s))) :
    let n := k+1
    let m := parameterCount (2*n) k s
    let _ := Fintype.ofFinite (DegreeMonomial (Fin (2*n)) n)
    ∃ E : IntermediateField E₀ K, Finite E ∧
      Nat.card E ≤ Fintype.card E₀ *
        max (sliceGridBound m (2*k+1) ((n+1)^(2*n)) (Nat.card (DegreeMonomial (Fin (2*n)) n))) 1 *
        max (displacementDegree m (2*k+1) (2*k+2)) 1 ∧
      ∃ advice : CurveAdvice E m,
        let Y := numberedTable E (2*n) k s
        let c := Int.castRingHom E ∘ coeffVector n p
        let G := advice.equations Y c (pairedDegreeExponent n) ((n+1)^(2*n))
        (∀ i, (G i).totalDegree ≤ 2*k+3) ∧
          ∃ branch : GeometricBranch Y c (fun i => genericRow (G i)),
            Finite (IsLocalRing.ResidueField branch.place) := by
  classical
  intro n m inst
  let c := Int.castRingHom E₀ ∘ coeffVector n p
  have hcast {E : Type u} [Field E] (i : E₀ →+* E) : i ∘ c = Int.castRingHom E ∘ coeffVector n p := by
    have hc' : i.comp (Int.castRingHom E₀) = Int.castRingHom E := Subsingleton.elim _ _
    funext j
    exact RingHom.congr_fun hc' _
  have hclosure : algebraMap E₀ K ∘ c ∈ imageClosure (Set.range
      (fun x : Fin m → K => fun i => eval x
        (map (algebraMap E₀ K) (numberedTable E₀ (2*n) k s i)))) := by
    change _ ∈ imageClosure (polynomialImage (fun i => map (algebraMap E₀ K) (numberedTable E₀ (2*n) k s i)))
    rw [hcast (algebraMap E₀ K), funext (numberedTable_map (algebraMap E₀ K) (2*n) k s)]
    exact hc
  obtain ⟨E,hE,hsize,a,hd,hg⟩ := branch_of_imageClosure (numberedTable E₀ (2*n) k s)
    c (pairedDegreeExponent n) (2*k+1) ((n+1)^(2*n)) (parameterCount_pos (by dsimp [n]; omega) k s)
    (numberedTable_degree E₀ (2*n) k s) (pairedDegreeExponent_injective n) (pairedDegreeExponent_lt n) hclosure
  have eqY := funext (numberedTable_map (algebraMap E₀ E) (2*n) k s)
  have eqc := hcast (algebraMap E₀ E)
  refine ⟨E,hE,?_,a,?_,?_⟩
  · rw [Nat.card_eq_fintype_card (α := DegreeMonomial (Fin (2*n)) n)]
    exact hsize
  · rw [← eqY, ← eqc]
    exact hd
  · rw [← eqY, ← eqc]
    exact hg

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueNumberedClosure
section

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

variable {V W K : Type*} [Field K]

private theorem pull_coeff (e : V ≃ W) (d : ℕ) (P : MvPolynomial V K) (i : DegreeMonomial W d) :
    coeffVector d (rename e P) i = coeffVector d P (pullIndex e d i) := by
  have he : (i.val.mapDomain e.symm).mapDomain e = i.val := by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
  change (rename e P).coeff i.val = P.coeff (i.val.mapDomain e.symm)
  simpa only [he] using coeff_rename_mapDomain e e.injective P (i.val.mapDomain e.symm)

/-- Reordering variables transports the affine image closure at the same gate count. -/
theorem geometricApprox_rename_equiv (e : V ≃ W) {d s : ℕ} {P : MvPolynomial V K}
    (h : geometricApprox d s P) : geometricApprox d s (rename e P) := by
  let f (i : DegreeMonomial W d) : MvPolynomial (DegreeMonomial V d) K := X (pullIndex e d i)
  have hc := imageClosure_polynomial h f
  unfold geometricApprox
  rw [show coeffVector d (rename e P) = (fun i => eval (coeffVector d P) (f i)) from
    funext fun i => (pull_coeff e d P i).trans (eval_X _).symm]
  refine imageClosure_mono ?_ hc
  rintro _ ⟨_, ⟨m, hm, c, rfl⟩, rfl⟩
  let proj : VPVNP.Projection K V W := fun i => .inl (e i)
  have hp : proj.hom = (rename (R := K) e).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [VPVNP.Projection.hom]
    · intro i
      simp [VPVNP.Projection.hom, proj]
  exact ⟨m, hm, c.subst proj id, by
    rw [VPVNP.Circuit.project_polynomial, hp]
    exact funext fun i => (pull_coeff e d c.polynomial i).trans (eval_X _).symm⟩

/-- Bijective numbering gives equivalent degree-component border approximations. -/
theorem borderApprox_rename_equiv_iff (e : V ≃ W) (d s : ℕ) (P : MvPolynomial V K) :
    BorderApprox d s (rename e P) ↔ BorderApprox d s P := by
  unfold BorderApprox
  rw [map_rename]
  constructor
  · intro h
    have h' := geometricApprox_rename_equiv e.symm h
    simpa only [rename_rename, Equiv.symm_comp_self, rename_id, AlgHom.id_apply] using h'
  · exact geometricApprox_rename_equiv e

/-- The full numbered-table closure needed to specialize the signed family. -/
theorem numbered_signed_tableClosure {F : Type*} [Field F] (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (h : BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1)))) :
    Int.castRingHom (AlgebraicClosure F) ∘ coeffVector (k+1) (rename e (Pstar (k+1))) ∈
      imageClosure (BranchSpecialization.polynomialImage
        (Branch.numberedTable (AlgebraicClosure F) (2*(k+1)) k s)) := by
  apply Branch.numbered_table_closure_of_borderApprox
  rw [map_rename, borderApprox_rename_equiv_iff]
  exact h

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalReduction
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial Crossing BranchSpecialization

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

/-- At a fixed positive characteristic the finite reduction and its table values
are chosen before the length, the circuit, and its ground field. -/
theorem fixed_prime_tables (p : ℕ) [Fact p.Prime] [CharP K p] (G : PaidIdentity K D m)
    (aux : ι → K) :
    ∃ (E : Type) (_ : Field E) (_ : CharP E p) (_ : Finite E) (y : G.Entry ⊕ ι → E),
      PreservesTables G aux y ∧
      ∀ (k s : ℕ) (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (F : Type u) [Field F] [CharP F p],
        BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) → NumberedClosure E k s ord := by
  obtain ⟨E, fE, cE, finiteE, y, _, preserve⟩ := G.finiteFieldWith aux p
  refine ⟨E, fE, cE, finiteE, y, preserve, ?_⟩
  intro k s ord F _ _ hp
  apply numbered_signed_tableClosure
  apply borderSize_le_iff.mp
  rw [borderSize_intCast_eq (K := E) (F := F) p]
  exact borderSize_le_iff.mpr hp

/-- In characteristic zero one prime works for the fixed layouts and every
coordinate in the coefficient vector, with bounded residue degree and polynomial
prime bit length. The exclusion size and residue-degree bound precede the length. -/
theorem varying_prime_tables [CharZero K] (G : PaidIdentity K D m) (aux : ι → K) :
    ∃ e B : ℕ, ∀ (k s : ℕ) (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
      (F : Type u) [Field F] [CharZero F],
      BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
        ∃ p : ℕ, p.Prime ∧ p ≤ 2 ^ ParseTable.tablePrimeExponent (Fin (2*(k+1))) k s e ∧
          ∃ (E : Type) (_ : Field E) (_ : CharP E p) (_ : Finite E) (y : G.Entry ⊕ ι → E),
            Nat.card E ≤ p^B ∧ PreservesTables G aux y ∧ NumberedClosure E k s ord := by
  obtain ⟨z,B,hz,reduce⟩ := G.goodReductionWith aux
  let e := Nat.clog 2 z.natAbs
  refine ⟨e,B,?_⟩
  intro k s ord F _ _ hp
  have numbered : BorderApprox (k+1) s (map (Int.castRingHom F) (rename ord (Pstar (k+1)))) := by
    rw [map_rename, borderApprox_rename_equiv_iff]
    exact hp
  obtain ⟨p,prime,bitBound,avoid,closure⟩ := ParseTable.exists_prime_preserving_tableClosure
    (rename ord (Pstar (k+1))) k s e z hz (Nat.le_pow_clog (by decide) _) numbered
  obtain ⟨E,fE,cE,finiteE,y,cardE,_,preserve⟩ := reduce p prime avoid
  refine ⟨p,prime,bitBound,E,fE,cE,finiteE,y,cardE,preserve,?_⟩
  unfold NumberedClosure
  rw [Branch.numberedTable_image]
  exact closure (AlgebraicClosure E)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCommonField
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing MvPolynomial

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type}

attribute [instance] CommonField.field CommonField.char_p CommonField.finite

/-- One polynomial bounds the prime bit length, and one fixed exponent bounds
the residue field degree, for every length and every small circuit. The fields
in the border hypothesis may vary with the length. -/
theorem commonField_of_borderApprox [Fintype ι] (q : ℕ) [CharP K q]
    (G : PaidIdentity K D m) (aux : ι → K) :
    ∃ B A C : ℕ, ∀ (k s : ℕ) (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
      (F : Type u) [Field F] [CharP F q],
      BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
        ∃ R : CommonField G aux q k s ord, Nat.card R.E₀ ≤ R.p ^ B ∧
          Nat.clog 2 R.p ≤ A * (2*(k+1)+s+1)^C := by
  rcases CharP.char_is_prime_or_zero K q with hq | rfl
  · let : Fact q.Prime := ⟨hq⟩
    obtain ⟨E, fE, cE, finiteE, y, hy, all⟩ := fixed_prime_tables.{u,v} q G aux
    refine ⟨Nat.card E, Nat.clog 2 q, 0, ?_⟩
    intro k s ord F _ _ hp
    let R : CommonField G aux q k s ord :=
      ⟨q,hq,Or.inr rfl,E,y,hy,all k s ord F hp⟩
    refine ⟨R, ?_, by simp [R]⟩
    exact (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hq.two_le _))
  · let := CharP.charP_to_charZero K
    obtain ⟨e,B,all⟩ := varying_prime_tables.{u,v} G aux
    obtain ⟨A,C,bound⟩ := ParseTable.exists_uniform_tablePrimeExponent_bound
    refine ⟨B,A*(e+1)^C,C,?_⟩
    intro k s ord F _ _
    let := CharP.charP_to_charZero F
    intro hp
    obtain ⟨p,prime,hpSize,E,fE,cE,finiteE,y,hcard,hy,hclosure⟩ := all k s ord F hp
    let R : CommonField G aux 0 k s ord :=
      ⟨p,prime,Or.inl rfl,E,y,hy,hclosure⟩
    refine ⟨R,hcard,?_⟩
    let M := 2*(k+1)+s+e
    have hexp := bound (Fin (2*(k+1))) k s e M (by simp [M]; omega) (by dsimp [M]; omega)
      (by dsimp [M]; omega) (by dsimp [M]; omega)
    change Nat.clog 2 p ≤ _
    calc
      Nat.clog 2 p ≤ ParseTable.tablePrimeExponent (Fin (2*(k+1))) k s e :=
        Nat.clog_le_of_le_pow hpSize
      _ ≤ A * (M+1)^C := hexp
      _ ≤ A * ((e+1)*(2*(k+1)+s+1))^C := by
        gcongr
        dsimp [M]
        nlinarith
      _ = _ := by rw [mul_pow]; ring

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCommonBranch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial Crossing Branch
open scoped Classical

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}

attribute [instance] AdvisedBranch.finite AdvisedBranch.finiteResidue

private theorem log_product_bound {a b c n : ℕ} (h : n ≤ a * max b 1 * max c 1) :
    Nat.clog 2 n ≤ Nat.clog 2 a + Nat.clog 2 b + Nat.clog 2 c := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add, pow_add]
  refine h.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) ?_) ?_)
  · exact max_le (Nat.le_pow_clog (by decide) _) Nat.one_le_two_pow
  · exact max_le (Nat.le_pow_clog (by decide) _) Nat.one_le_two_pow

/-- The table closure from the common specialization supplies one finite branch.
Its field bit length costs only the initial constants and the two bounded
geometric choices. -/
theorem CommonField.exists_advisedBranch (R : CommonField G aux q k s ord) :
    ∃ chart : AdvisedBranch R, Nat.clog 2 (Nat.card chart.E) ≤
      Nat.clog 2 (Nat.card R.E₀) + pairedChoiceBitBudget (k+1) s := by
  let := Fintype.ofFinite R.E₀
  have hc := numbered_branch_of_tableClosure R.E₀ (AlgebraicClosure R.E₀)
    k s (rename ord (Pstar (k+1))) R.closure
  obtain ⟨E,hE,hcard,a,deg,b,hb⟩ := hc
  let chart : AdvisedBranch R := ⟨E,a,deg,b⟩
  refine ⟨chart,?_⟩
  have ht := log_product_bound hcard
  change Nat.clog 2 (Nat.card E) ≤ _
  rw [Nat.card_eq_fintype_card (α := R.E₀)]
  dsimp only [pairedChoiceBitBudget]
  rw [show 2*(k+1)-1 = 2*k+1 by omega, show 2*k+1+1 = 2*k+2 by omega, ← Nat.add_assoc]
  exact ht

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCommonAdvice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing MvPolynomial Branch VPVNP
open scoped Classical

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

private theorem field_clog_of_card {p B f : ℕ} (hf : f ≤ p^B) :
    Nat.clog 2 f ≤ Nat.clog 2 p * B := by
  apply Nat.clog_le_of_le_pow
  rw [pow_mul]
  exact hf.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) B)

/-- For all lengths and every field of a fixed characteristic, a small border
circuit yields one common finite scalar field, one nonsingular arithmetic
branch and a polynomial bound for the scalar data, before any pin is selected. -/
theorem joint_advice_of_borderApprox (q : ℕ) [CharP K q]
    (G : PaidIdentity K D m) (aux : ι → K) :
    ∃ A C : ℕ, ∀ (k s : ℕ) (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
      (F : Type u) [Field F] [CharP F q],
      BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
        ∃ (R : CommonField G aux q k s ord) (chart : AdvisedBranch R),
          chartBitBudget (Fintype.card (G.Entry ⊕ ι)) (pairedTableParameters (k+1) s)
            (Nat.clog 2 (Nat.card chart.E)) (Nat.clog 2 R.p) ≤ A*(2*(k+1)+s+2)^C := by
  obtain ⟨B,A,C,select⟩ := commonField_of_borderApprox.{u,v} q G aux
  obtain ⟨a,c,choice⟩ := uniform_paired_choice_bits
  let u := Fintype.card (G.Entry ⊕ ι)
  let prime (M : ℕ) := A*M^C
  let field (M : ℕ) := prime M * B + a*(M+1)^c
  let h (M : ℕ) := M*M + M^2*M^3
  let bound (M : ℕ) := chartBitBudget u (h M) (field M) (prime M)
  have hi := PolynomiallyBounded.id
  have hp : PolynomiallyBounded prime := (PolynomiallyBounded.const A).mul (hi.pow C)
  have hf : PolynomiallyBounded field :=
    (hp.mul (PolynomiallyBounded.const B)).add ((PolynomiallyBounded.const a).mul ((hi.add (PolynomiallyBounded.const 1)).pow c))
  have hh : PolynomiallyBounded h := (hi.mul hi).add ((hi.pow 2).mul (hi.pow 3))
  have hb : PolynomiallyBounded bound :=
    (hp.add ((((PolynomiallyBounded.const u).add (hh.mul (hh.add (PolynomiallyBounded.const 3)))).add (PolynomiallyBounded.const 1)).mul
      (hf.add (PolynomiallyBounded.const 1)))).add ((PolynomiallyBounded.const 2).mul (hh.add (PolynomiallyBounded.const 1)))
  obtain ⟨a',c',upper⟩ := hb.exists_global_bound
  refine ⟨a',c',?_⟩
  intro k s ord F _ _ hp'
  obtain ⟨R,hbase,hprime⟩ := select k s ord F hp'
  obtain ⟨chart,he⟩ := R.exists_advisedBranch
  let M := 2*(k+1)+s+1
  have h₁ : pairedTableParameters (k+1) s ≤ h M := by
    refine (pairedTableParameters_le ..).trans ?_
    have hn : k+1 ≤ M := by dsimp [M]; omega
    have h2 : 2*(k+1) ≤ M := by dsimp [M]; omega
    change M*(2*(k+1)) + (k+1)^2*M^3 ≤ M*M + M^2*M^3
    gcongr
  have h₂ : Nat.clog 2 (Nat.card chart.E) ≤ field M := by
    refine he.trans (Nat.add_le_add ?_ (choice M (k+1) s (by dsimp [M]; omega) (by dsimp [M]; omega)))
    exact (field_clog_of_card hbase).trans (Nat.mul_le_mul_right _ hprime)
  refine ⟨R,chart,?_⟩
  calc
    _ ≤ bound M := by
      dsimp only [bound, chartBitBudget, u]
      gcongr
    _ ≤ _ := upper M

variable {a b h copies width : ℕ}

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueAdviceBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open VPVNP ParseTable

/-- A concrete common majorant for every arithmetic-branch advice equation. -/
theorem adviceGateBudget_le {v k s M : ℕ} (hv : v ≤ M) (hk : k ≤ M) (hs : s ≤ M) :
    adviceGateBudget v k s ≤ 64 * (M+1)^5 := by
  have hcount : parameterCount v k s ≤ (v+s+1)*v + (k+1)^2*(v+s+1)^3 := by
    simpa only [parameterCount, Fintype.card_fin] using parameter_count_le (Fin v) k s
  unfold adviceGateBudget tableGateBudget
  calc
    _ ≤ (k+1)*(v+s+1)*(2*v+3*((k+1)*(v+s+1)*(v+s+1))) +
        2*((v+s+1)*v + (k+1)^2*(v+s+1)^3 + 1) + 7 := by gcongr
    _ ≤ (M+1)*(M+M+1)*(2*M+3*((M+1)*(M+M+1)*(M+M+1))) +
        2*((M+M+1)*M + (M+1)^2*(M+M+1)^3 + 1) + 7 := by gcongr
    _ ≤ _ := by ring_nf; omega

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalBranchScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Branch MvPolynomial
open scoped Classical

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

/-- Binary length of the full degree bound depends logarithmically on both
replication counts, the number of parameters, and the parse degree. -/
theorem batchDegree_bits (teams h r k : ℕ) :
    Nat.clog 2 (batchDegree teams h r k + 1) ≤
      Nat.clog 2 (teams+1) + Nat.clog 2 (h+1) + Nat.clog 2 (r+1) + Nat.clog 2 (2*k+2) := by
  let b := Nat.clog 2 (r*(2*k+1)+1)
  have z : r*(2*k+1)+1 ≤ (r+1)*(2*k+2) := by nlinarith
  have w : b ≤ Nat.clog 2 (r+1) + Nat.clog 2 (2*k+2) := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    exact z.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _))
  apply Nat.clog_le_of_le_pow
  rw [Nat.add_assoc (Nat.clog 2 (teams+1) + _) _ _, pow_add, pow_add]
  have hb : 1 ≤ 2^b := Nat.one_le_two_pow
  calc
    batchDegree teams h r k + 1 ≤ (teams+1)*(h+1)*2^b := by
      change teams*h*(2^b-1)+1 ≤ _
      have hl := Nat.sub_le (2^b) 1
      nlinarith only [Nat.mul_le_mul_left (teams*h) hl, hb, Nat.zero_le (teams*2^b), Nat.zero_le (h*2^b)]
    _ ≤ _ := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _))
      (Nat.pow_le_pow_right (by decide) w)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalReaderInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP
open scoped Classical

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
variable {R : CommonField G aux q k s ord}

theorem AdvisedBranch.degreeSum_le (chart : AdvisedBranch R) :
    chart.degreeSum ≤ pairedTableParameters (k+1) s * (2*k+3) := by
  apply (Finset.sum_le_sum (fun i _ => chart.degree i)).trans_eq
  simp

private theorem clog_two_le (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

/-- All seven reader inputs are bounded by one polynomial. The ceiling on the
batch count is logarithmic. The number of teams and the binary width of each
expanded multiplicity are separate parameters of the physical construction. -/
theorem common_reader_inputs [Fintype ι] (q : ℕ) [CharP K q] (G : PaidIdentity K D m)
    (aux : ι → K) :
    ∃ A C : ℕ, ∀ (k s teams r multBits M : ℕ), 2*(k+1)+s+1 ≤ M → teams ≤ M →
      Nat.clog 2 (r+1) ≤ M → multBits ≤ M →
      ∀ (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (F : Type u) [Field F] [CharP F q],
      BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
        ∃ (R : CommonField G aux q k s ord) (chart : AdvisedBranch R),
          ReaderInputs chart teams r multBits (A*(M+1)^C) := by
  obtain ⟨A,C,chooseChart⟩ := joint_advice_of_borderApprox.{u,v} q G aux
  let u := Fintype.card (G.Entry ⊕ ι)
  let h (M : ℕ) := M*M + M^2*M^3
  let budget (M : ℕ) := h M + (h M*(M+3)+1) + (3*M+h M+4) + A*(M+1)^C + 64*(M+1)^5 + u + M
  have hi := PolynomiallyBounded.id
  have hh : PolynomiallyBounded h := (hi.mul hi).add ((hi.pow 2).mul (hi.pow 3))
  have degreeCost := (hh.mul (hi.add (.const 3))).add (.const 1)
  have bitCost := (((PolynomiallyBounded.const 3).mul hi).add hh).add (.const 4)
  have adviceCost := (PolynomiallyBounded.const A).mul ((hi.add (.const 1)).pow C)
  have gateCost := (PolynomiallyBounded.const 64).mul ((hi.add (.const 1)).pow 5)
  have hbudget : PolynomiallyBounded budget :=
    ((((((hh.add degreeCost).add bitCost).add adviceCost).add gateCost).add (.const u)).add hi)
  obtain ⟨A',C',uniform⟩ := hbudget.exists_global_bound
  refine ⟨A',C',?_⟩
  intro k s teams r mb M hM hteams hr hmb ord F _ _ hp
  obtain ⟨R,chart,hdata⟩ := chooseChart k s ord F hp
  have hn : k+1 ≤ M := by omega
  have hv : 2*(k+1) ≤ M := by omega
  let count := pairedTableParameters (k+1) s
  have hcount : count ≤ h M := by
    refine (pairedTableParameters_le ..).trans ?_
    change (2*(k+1)+s+1)*(2*(k+1)) + (k+1)^2*(2*(k+1)+s+1)^3 ≤ M*M+M^2*M^3
    gcongr
  have hsum := (clog_two_le (chart.degreeSum+1)).trans
    (Nat.succ_le_succ (chart.degreeSum_le.trans (Nat.mul_le_mul hcount (show 2*k+3 ≤ M+3 by omega))))
  have hdeg := batchDegree_bits teams count r k
  have hmono : Nat.clog 2 (batchDegree teams count r k + 1) ≤ 3*M+h M+4 := by
    have ht := clog_two_le (teams+1)
    have hh := clog_two_le (count+1)
    have hk := clog_two_le (2*k+2)
    omega
  let f := Nat.clog 2 (Nat.card chart.E)
  have hfield : f ≤ A*(M+1)^C := by
    have hf : f ≤ chartBitBudget u count f (Nat.clog 2 R.p) := by
      unfold chartBitBudget
      nlinarith [Nat.zero_le ((u+count*(count+3))*f)]
    exact (hf.trans hdata).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) _))
  have hg := adviceGateBudget_le hv (show k ≤ M by omega) (show s ≤ M by omega)
  have hu := uniform M
  dsimp only [budget] at hu
  refine ⟨R,chart,⟨hcount.trans ?_,hsum.trans ?_,hmono.trans ?_,hfield.trans ?_,hg.trans ?_,?_,?_⟩⟩
  all_goals omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalUniformResources
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP Filter
open scoped Classical

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

theorem ReaderInputs.mono {G : PaidIdentity K D m} {aux : ι → K} {q k s : ℕ}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField G aux q k s ord}
    {chart : AdvisedBranch R} {teams r bits T U : ℕ}
    (h : ReaderInputs chart teams r bits T) (htu : T ≤ U) : ReaderInputs chart teams r bits U :=
  ⟨h.parameters.trans htu, h.degrees.trans htu, h.monomials.trans htu,
    h.fieldBits.trans htu, h.gates.trans htu, h.labels.trans htu, h.multiplicities.trans htu⟩

/-- A polynomial in the entire Section 9 advice parameter fits below the
batch count with the exact roundings, even when the candidate size varies. -/
theorem polynomial_at_adviceScale_lt_batch {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ)
    {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∀ᶠ n : ℕ in atTop, f (adviceScale σ ρ n) < stretch ρ n := by
  obtain ⟨A,C,bound⟩ := hf.exists_global_bound
  filter_upwards [advice_polynomial_lt_batch hσ hσρ (A*2^C) C, eventually_ge_atTop 1]
    with n hr hn
  let M := adviceScale σ ρ n
  have hM : 1 ≤ M := by dsimp [M,adviceScale]; omega
  calc
    f M ≤ A*(M+1)^C := bound M
    _ ≤ A*(2*M)^C := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) _)
    _ = A*2^C*M^C := by rw [mul_pow]; ring
    _ < _ := hr

/-- Select one polynomial ceiling that covers the number of physical teams,
the word and tally widths, and all numerical inputs of the actual reader.
These choices precede the field, finite chart and distinguished pin. -/
theorem eventually_reader_inputs (q : ℕ) [CharP K q] (G : PaidIdentity K D m) (aux : ι → K)
    {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ) (physical : ℕ → ℕ) {W e : ℕ}
    (hphysical : ∀ᶠ n : ℕ in atTop, physical n ≤ W*(adviceScale σ ρ n+1)^e) :
    ∃ ceiling : ℕ → ℕ, PolynomiallyBounded ceiling ∧
      (∀ A C : ℕ, ∀ᶠ n : ℕ in atTop, A*(ceiling (adviceScale σ ρ n)+1)^C < stretch ρ n) ∧
      ∀ᶠ n : ℕ in atTop, let T := ceiling (adviceScale σ ρ n)
        physical n ≤ T ∧ ∀ k, k+1 = n → ∀ s ≤ stretch σ n, ∀ teams ≤ physical n,
        ∀ multBits ≤ physical n,
        ∀ (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (F : Type u) [Field F] [CharP F q],
          BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
          ∃ (R : CommonField G aux q k s ord) (chart : AdvisedBranch R),
            ReaderInputs chart teams (stretch ρ n) multBits T := by
  obtain ⟨A,C,chooseData⟩ := common_reader_inputs.{u,v} q G aux
  let room (M : ℕ) := 3*(M+1) + W*(M+1)^e
  let ceiling (M : ℕ) := A*(room M+1)^C + room M
  have h1 := PolynomiallyBounded.id.add (.const 1)
  have hroom : PolynomiallyBounded room := ((PolynomiallyBounded.const 3).mul h1).add
    ((PolynomiallyBounded.const W).mul (h1.pow e))
  have hc : PolynomiallyBounded ceiling :=
    ((PolynomiallyBounded.const A).mul ((hroom.add (.const 1)).pow C)).add hroom
  refine ⟨ceiling,hc,fun A' C' => polynomial_at_adviceScale_lt_batch hσ hσρ
    ((PolynomiallyBounded.const A').mul ((hc.add (.const 1)).pow C')),?_⟩
  filter_upwards [hphysical] with n hphys
  let M := adviceScale σ ρ n
  have hr : physical n ≤ room M := hphys.trans (Nat.le_add_left _ _)
  have ht : room M ≤ ceiling M := Nat.le_add_left _ _
  refine ⟨hr.trans ht,?_⟩
  intro k hk s hs teams hteams mb hmb ord F _ _ hp
  have hm : 2*(k+1)+s+1 ≤ room M := by dsimp [room,M,adviceScale]; omega
  have hlog : Nat.clog 2 (stretch ρ n+1) ≤ room M := by dsimp [room,M,adviceScale]; omega
  obtain ⟨R,chart,hchart⟩ := chooseData k s teams (stretch ρ n) mb (room M)
    hm (hteams.trans hr) hlog (hmb.trans hr) ord F hp
  exact ⟨R,chart,hchart.mono (Nat.le_add_right _ _)⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

theorem solution.{endpointU0, endpointU1} : type_of% @OAI.Computability.BorderVNP.Diagonal.eventually_reader_inputs.{endpointU0, endpointU1} := @OAI.Computability.BorderVNP.Diagonal.eventually_reader_inputs.{endpointU0, endpointU1}
