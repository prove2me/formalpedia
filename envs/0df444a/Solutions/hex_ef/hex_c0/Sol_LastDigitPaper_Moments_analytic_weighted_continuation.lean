-- Prove2me | solution 1 for LastDigitPaper.Moments.analytic_weighted_continuation
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T19:12:35.126877+00:00
-- url     : https://prove2.me/submissions/7d02cf41-c70d-41ed-8240-39c64999089e

import Mathlib
import Definitions.hex_4d.hex_53.Def_Paper_ContourDefs_Defs
import Definitions.hex_8e.hex_f2.Def_Paper_Moments_Defs
import Theorems.hex_8e.hex_6f.Thm_LastDigitPaper_Moments_nonzero_of_mem_off_residuePoles
namespace LastDigitPaper
end LastDigitPaper
namespace PrimeEndings
end PrimeEndings
namespace UniversalVanishing
end UniversalVanishing
namespace ZeroCriteria
end ZeroCriteria
namespace analyticOrderAt
end analyticOrderAt
namespace prime_mod30
end prime_mod30
namespace primesSpec
end primesSpec
namespace LastDigitPaper.Contour
end LastDigitPaper.Contour
namespace LastDigitPaper.Moments
end LastDigitPaper.Moments
namespace LastDigitPaper.Series
end LastDigitPaper.Series
namespace LastDigitPaper.Zeta
end LastDigitPaper.Zeta
namespace PrimeEndings.Digits
end PrimeEndings.Digits
namespace PrimeEndings.Wheel30
end PrimeEndings.Wheel30
namespace PrimeEndings.ZetaBridge
end PrimeEndings.ZetaBridge
namespace UniversalVanishing.ContourBounds
end UniversalVanishing.ContourBounds
namespace UniversalVanishing.ExplicitFormula
end UniversalVanishing.ExplicitFormula
namespace UniversalVanishing.Normalization
end UniversalVanishing.Normalization
namespace UniversalVanishing.PrimeConnections
end UniversalVanishing.PrimeConnections
namespace ZeroCriteria.onCriticalLine_of_riemannHypothesis
end ZeroCriteria.onCriticalLine_of_riemannHypothesis
namespace LastDigitPaper.Contour.ClosedRectangle
end LastDigitPaper.Contour.ClosedRectangle
namespace LastDigitPaper.Contour.IsSievePrime
end LastDigitPaper.Contour.IsSievePrime
namespace LastDigitPaper.Contour.OpenRectangle
end LastDigitPaper.Contour.OpenRectangle
namespace LastDigitPaper.Contour.correctionPoint
end LastDigitPaper.Contour.correctionPoint
namespace LastDigitPaper.Contour.twoPiIInv
end LastDigitPaper.Contour.twoPiIInv
namespace LastDigitPaper.Moments.Admissibility
end LastDigitPaper.Moments.Admissibility
namespace LastDigitPaper.Moments.D40Continuation
end LastDigitPaper.Moments.D40Continuation
namespace LastDigitPaper.Moments.auxiliary
end LastDigitPaper.Moments.auxiliary
namespace LastDigitPaper.Moments.auxiliaryCorrectionIndices
end LastDigitPaper.Moments.auxiliaryCorrectionIndices
namespace LastDigitPaper.Moments.factor
end LastDigitPaper.Moments.factor
namespace LastDigitPaper.Moments.finiteD40
end LastDigitPaper.Moments.finiteD40
namespace LastDigitPaper.Moments.principalPoles
end LastDigitPaper.Moments.principalPoles
namespace LastDigitPaper.Moments.residuePoles
end LastDigitPaper.Moments.residuePoles
namespace LastDigitPaper.Series.copLambda
end LastDigitPaper.Series.copLambda
namespace LastDigitPaper.Series.residueD
end LastDigitPaper.Series.residueD
namespace LastDigitPaper.Series.zetaLocal
end LastDigitPaper.Series.zetaLocal
namespace PrimeEndings.Wheel30.survives
end PrimeEndings.Wheel30.survives
namespace UniversalVanishing.ExplicitFormula.normalizedPsi
end UniversalVanishing.ExplicitFormula.normalizedPsi
namespace UniversalVanishing.ExplicitFormula.zeroTerm
end UniversalVanishing.ExplicitFormula.zeroTerm
namespace UniversalVanishing.PrimeConnections.coprimePsi
end UniversalVanishing.PrimeConnections.coprimePsi
namespace UniversalVanishing.PrimeConnections.psiSelect
end UniversalVanishing.PrimeConnections.psiSelect
namespace UniversalVanishing.PrimeConnections.residuePsi
end UniversalVanishing.PrimeConnections.residuePsi
namespace UniversalVanishing.PrimeConnections.truncatedD10
end UniversalVanishing.PrimeConnections.truncatedD10
namespace UniversalVanishing.PrimeConnections.truncatedResidueD
end UniversalVanishing.PrimeConnections.truncatedResidueD
namespace LastDigitPaper.Moments.Admissibility.correctionIndexSet
end LastDigitPaper.Moments.Admissibility.correctionIndexSet
namespace LastDigitPaper.Moments.Admissibility.correctionIndices
end LastDigitPaper.Moments.Admissibility.correctionIndices

/-!
# Corrected contour moments (R50)

E3 supplies the general simple-pole residue theorem. The local pole and weight
computations below are proved. The index set for corrections is `{2,3,5}`, and
integer-index pairs preserve multiplicity at common points (notably at zero).
-/

open Complex Filter Set DirichletCharacter ArithmeticFunction
open scoped Topology Interval Classical

namespace LastDigitPaper.Moments

open LastDigitPaper.Series LastDigitPaper.Contour





























lemma analyticAt_cpow_sub_one {p : ℕ} (hp : 0 < p) (x : ℂ) :
    AnalyticAt ℂ (fun y : ℂ => (p : ℂ) ^ y - 1) x := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  exact (((differentiable_id.const_cpow (.inl hp0)).sub_const 1).analyticAt x)

































































lemma auxiliaryCorrectionIndices_sievePrimes (K : Finset (ℕ × ℤ)) :
    ∀ u ∈ auxiliaryCorrectionIndices K, IsSievePrime u.1 := by
  intro u hu
  have he : u = (2, 0) ∨ u = (3, 0) ∨ u = (5, 0) := by
    simpa [auxiliaryCorrectionIndices] using hu
  rcases he with h | h | h <;> subst u <;> decide


















lemma finiteD40_three_equals_continuation (K : Finset (ℕ × ℤ)) (s : ℂ) :
    finiteD40 (auxiliaryCorrectionIndices K) s = D40Continuation s := by
  simp [finiteD40, auxiliaryCorrectionIndices, D40Continuation]
  ring













lemma analyticAt_finset_sum {α : Type*} [DecidableEq α] {F : α → ℂ → ℂ} {x : ℂ}
    {S : Finset α} (h : ∀ q ∈ S, AnalyticAt ℂ (F q) x) :
    AnalyticAt ℂ (fun s => ∑ q ∈ S, F q s) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [analyticAt_const]
  | @insert q S hq ih =>
      have heq : (fun s => ∑ r ∈ insert q S, F r s) =
          F q + (fun s => ∑ r ∈ S, F r s) := by
        funext s
        simp [Finset.sum_insert, hq]
      rw [heq]
      exact (h q (by simp)).add (ih (fun r hr => h r (by simp [hr])))














end LastDigitPaper.Moments


/-!
# Corrected contour moments (R50)

E3 supplies the general simple-pole residue theorem. The local pole and weight
computations below are proved. The index set for corrections is `{2,3,5}`, and
integer-index pairs preserve multiplicity at common points (notably at zero).
-/

open Complex Filter Set DirichletCharacter ArithmeticFunction
open scoped Topology Interval Classical


open LastDigitPaper.Series LastDigitPaper.Contour


































































































































open LastDigitPaper.Moments

lemma solution {K Z _K : Finset ℂ} {Kidx : Finset (ℕ × ℤ)} {z w : ℂ}
    (hK : ∀ p k, (p, k) ∈ Kidx ↔ IsSievePrime p ∧ correctionPoint p k ∈ OpenRectangle z w)
    (hZ : ∀ ρ, ρ ∈ Z ↔ ρ ∈ OpenRectangle z w ∧ riemannZeta ρ = 0 ∧ ρ ≠ 1)
    (hB : ∀ x ∈ RectangleBoundary z w,
      riemannZeta x ≠ 0 ∧ x ≠ 1 ∧ ∀ p k, IsSievePrime p → factor (p, k) x ≠ 0)
    {x : ℂ} (hx : x ∈ ClosedRectangle z w \ (residuePoles Z K Kidx z w : Set ℂ))
    (j : ℕ) : AnalyticAt ℂ (fun s => s ^ j * D40Continuation s) x := by
  have h := nonzero_of_mem_off_residuePoles (_K := Z) hK hZ hB hx
  have hz : AnalyticAt ℂ riemannZeta x :=
    differentiableOn_riemannZeta.analyticAt (isOpen_compl_singleton.mem_nhds h.1)
  have hD : AnalyticAt ℂ (fun s => - deriv riemannZeta s / riemannZeta s) x :=
    hz.deriv.neg.div hz h.2.1
  have hL : AnalyticAt ℂ (fun s => ∑ q ∈ auxiliaryCorrectionIndices Kidx,
      (Real.log q.1 : ℂ) / ((q.1 : ℂ) ^ s - 1)) x := by
    apply analyticAt_finset_sum
    intro q hq
    have hp := auxiliaryCorrectionIndices_sievePrimes Kidx q hq
    have hf : factor q x ≠ 0 := h.2.2 q.1 q.2 hp
    have he : ((q.1 : ℂ) ^ x - 1) ≠ 0 := by
      intro hz0
      have hqpow := sub_eq_zero.mp hz0
      apply hf
      rw [factor, Complex.cpow_neg, hqpow, inv_one, sub_self]
    exact analyticAt_const.div (analyticAt_cpow_sub_one (by
      simp only [IsSievePrime] at hp
      omega) x) he
  have fEq : (fun s : ℂ => s ^ j * D40Continuation s) =
      (fun s => s ^ j * finiteD40 (auxiliaryCorrectionIndices Kidx) s) := by
    funext s
    rw [finiteD40_three_equals_continuation Kidx s]
  rw [fEq]
  exact (show AnalyticAt ℂ (fun s : ℂ => s ^ j) x from
    (differentiable_id.pow j).analyticAt x).mul (hD.sub hL)
