-- Prove2me | solution 1 for CSPIdealMem.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @KateResearch
-- created : 2026-12-03T02:45:08.806554+00:00
-- url     : https://prove2.me/submissions/83362033-0a86-4f13-bdb9-5e16608315fd

import Mathlib
import Definitions.hex_af.hex_fb.Def_CSPIdealMem_EvalSpace

open scoped BigOperators
namespace KateCSP

theorem evaluation_span {D : Type} {E : Type} [Fintype E]
    (d : ℕ) (v : D → ℚ) (w : E → D → ℚ) (lam : E → ℚ)
    (h : ∀ m : D →₀ ℕ, (m.sum fun _ e => e) ≤ d →
      MvPolynomial.eval v (MvPolynomial.monomial m 1) =
        ∑ e, lam e * MvPolynomial.eval (w e) (MvPolynomial.monomial m 1))
    (P : MvPolynomial D ℚ) (hd : P.totalDegree ≤ d) :
    MvPolynomial.eval v P = ∑ e, lam e * MvPolynomial.eval (w e) P := by
  classical
  have ev (f : D → ℚ) :
      MvPolynomial.eval f P =
        ∑ m ∈ P.support, P.coeff m * MvPolynomial.eval f (MvPolynomial.monomial m 1) := by
    conv_lhs => rw [P.as_sum]
    rw [MvPolynomial.eval_sum]
    apply Finset.sum_congr rfl
    intro m hm
    simp [MvPolynomial.eval_monomial]
  rw [ev]
  simp_rw [ev (w _), Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  rw [h m ((MvPolynomial.le_totalDegree hm).trans hd), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  ring

end KateCSP

open CSPIdealMem
open Classical in
theorem solution (D : Finset ℚ) (hD : D.Nonempty)
    (Γ : ConstraintLanguage D) (d : ℕ)
    (lam : (D → D) → ℚ)
    (h51 : mapVec d id = ∑ e ∈ Finset.univ.filter (IsCovered Γ), lam e • mapVec d e) :
    ∀ (X : Type) [Fintype X] (φ : X → D) (f₀ : MvPolynomial X ℚ), f₀.totalDegree ≤ d →
      MvPolynomial.eval (fun x => ((φ x : D) : ℚ)) f₀ =
        ∑ e ∈ Finset.univ.filter (IsCovered Γ),
          lam e * MvPolynomial.eval (fun x => ((e (φ x) : D) : ℚ)) f₀ := by
  intro X _ φ f₀ hd
  let P := MvPolynomial.rename φ f₀
  have hP : P.totalDegree ≤ d := (MvPolynomial.totalDegree_rename_le φ f₀).trans hd
  have hcoord (m : D →₀ ℕ) (hm : (m.sum fun _ e => e) ≤ d) :
      MvPolynomial.eval (fun x : D => (x : ℚ)) (MvPolynomial.monomial m 1) =
        ∑ e : D → D, (if IsCovered Γ e then lam e else 0) *
          MvPolynomial.eval (fun x => ((e x : D) : ℚ)) (MvPolynomial.monomial m 1) := by
    have hh := congrFun h51 (⟨m, by simpa [Finsupp.degree_apply, Finsupp.sum] using hm⟩ : Mon D d)
    let z : Mon D d := ⟨m, by simpa [Finsupp.degree_apply, Finsupp.sum] using hm⟩
    have hs (s : Finset (D → D)) : (∑ e ∈ s, lam e • mapVec d e) z = ∑ e ∈ s, lam e * mapVec d e z := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert e s he ih => simp [Finset.sum_insert he, ih, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change mapVec d id z = (∑ e ∈ Finset.univ.filter (IsCovered Γ), lam e • mapVec d e) z at hh
    rw [hs] at hh
    simp only [Pi.smul_apply, smul_eq_mul, mapVec, assignVec, evalVec, id_eq, z] at hh
    simpa only [Finset.sum_filter, ite_mul, zero_mul] using hh
  have h := KateCSP.evaluation_span d (fun x : D => (x : ℚ))
    (fun (e : D → D) x => ((e x : D) : ℚ)) (fun e => if IsCovered Γ e then lam e else 0)
    hcoord P hP
  simpa only [P, MvPolynomial.eval_rename, Function.comp_def, Finset.sum_filter, ite_mul, zero_mul] using h

