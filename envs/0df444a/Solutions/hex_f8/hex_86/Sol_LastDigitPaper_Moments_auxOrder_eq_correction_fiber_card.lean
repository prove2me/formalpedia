-- Prove2me | solution 1 for LastDigitPaper.Moments.auxOrder_eq_correction_fiber_card
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T19:13:25.303439+00:00
-- url     : https://prove2.me/submissions/970480a2-b41e-452e-84c9-b3c3383468b9

import Mathlib
import Definitions.hex_4d.hex_53.Def_Paper_ContourDefs_Defs
import Definitions.hex_8e.hex_f2.Def_Paper_Moments_Defs
import Theorems.hex_ba.hex_7d.Thm_LastDigitPaper_Moments_factor_order_at_lattice
import Theorems.hex_d7.hex_28.Thm_LastDigitPaper_Moments_factor_zero_iff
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















lemma log_sievePrime_ne_zero {p : ℕ} (hp : IsSievePrime p) : (Real.log p : ℂ) ≠ 0 := by
  have hp1 : (1 : ℝ) < p := by
    have hp1 : 1 < p := by simp only [IsSievePrime] at hp; omega
    exact_mod_cast hp1
  exact_mod_cast (Real.log_pos hp1).ne'

lemma twoPiI_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne'))
    Complex.I_ne_zero

lemma correctionPoint_injective {p : ℕ} (hp : IsSievePrime p) :
    Function.Injective (correctionPoint p) := by
  intro k l hkl
  have hmul : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) := by
    have heq := congrArg (fun y : ℂ => y * (Real.log p : ℂ)) hkl
    simpa only [correctionPoint, div_mul_cancel₀ _ (log_sievePrime_ne_zero hp)] using heq
  have hcast : (k : ℂ) = (l : ℂ) := by
    apply mul_left_cancel₀ twoPiI_ne_zero
    exact hmul
  exact_mod_cast hcast





lemma factor_zero_at_lattice {p : ℕ} (hp : IsSievePrime p) (k : ℤ) :
    factor (p, k) (correctionPoint p k) = 0 :=
  (factor_zero_iff hp k _).mpr ⟨k, rfl⟩

lemma analyticAt_one_sub_cpow_neg {p : ℕ} (hp : 0 < p) (s : ℂ) :
    AnalyticAt ℂ (fun y : ℂ => 1 - (p : ℂ) ^ (-y)) s := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  exact ((differentiable_id.neg.const_cpow (.inl hp0)).const_sub 1).analyticAt s



lemma analyticAt_factor {q : ℕ × ℤ} (hp : IsSievePrime q.1) (s : ℂ) :
    AnalyticAt ℂ (factor q) s := by
  have hp' : 0 < q.1 := by simp only [IsSievePrime] at hp; omega
  exact analyticAt_one_sub_cpow_neg hp' s





lemma factor_order_zero_of_ne_lattice {p : ℕ} (hp : IsSievePrime p) {k : ℤ} {s : ℂ}
    (hs : factor (p, k) s ≠ 0) : analyticOrderNatAt (factor (p, k)) s = 0 := by
  have ha := analyticAt_factor (q := (p, k)) hp s
  have hne : factor (p, k) s ≠ 0 := hs
  have hzero : analyticOrderAt (factor (p, k)) s = 0 := ha.analyticOrderAt_eq_zero.mpr hne
  simp [analyticOrderNatAt, hzero]

























































lemma auxiliaryCorrectionIndices_sievePrimes (K : Finset (ℕ × ℤ)) :
    ∀ u ∈ auxiliaryCorrectionIndices K, IsSievePrime u.1 := by
  intro u hu
  have he : u = (2, 0) ∨ u = (3, 0) ∨ u = (5, 0) := by
    simpa [auxiliaryCorrectionIndices] using hu
  rcases he with h | h | h <;> subst u <;> decide

lemma mem_auxiliaryCorrectionIndices {K : Finset (ℕ × ℤ)} {p : ℕ}
    (hp : IsSievePrime p) : (p, 0) ∈ auxiliaryCorrectionIndices K := by
  rcases hp with h | h | h <;> simp [h, auxiliaryCorrectionIndices]

lemma auxiliary_index_canonical {K : Finset (ℕ × ℤ)} {u : ℕ × ℤ}
    (hu : u ∈ auxiliaryCorrectionIndices K) : u = (u.1, 0) := by
  have he : u = (2, 0) ∨ u = (3, 0) ∨ u = (5, 0) := by
    simpa [auxiliaryCorrectionIndices] using hu
  rcases he with h | h | h <;> subst u <;> rfl

lemma correctionImage_open {K : Finset (ℕ × ℤ)} {z w : ℂ}
    (hK : ∀ p k, (p, k) ∈ K ↔ IsSievePrime p ∧ correctionPoint p k ∈ OpenRectangle z w)
    {x : ℂ} (hx : x ∈ correctionImage K) : x ∈ OpenRectangle z w := by
  rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
  exact ((hK q.1 q.2).mp hq).2





lemma factor_natOrder_cases {p : ℕ} (hp : IsSievePrime p) (k : ℤ) (x : ℂ) :
    analyticOrderNatAt (factor (p, k)) x = if factor (p, k) x = 0 then 1 else 0 := by
  by_cases hx : factor (p, k) x = 0
  · obtain ⟨l, rfl⟩ := (factor_zero_iff hp k x).mp hx
    have hzero := (factor_zero_iff hp k _).mpr ⟨l, rfl⟩
    have hfun : factor (p, k) = factor (p, l) := by rfl
    rw [if_pos hzero, hfun, factor_order_at_lattice hp l]
  · simp [hx, factor_order_zero_of_ne_lattice hp hx]



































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

set_option backward.isDefEq.respectTransparency false in
lemma solution {K : Finset (ℕ × ℤ)} {z w : ℂ}
    (hK : ∀ p k, (p, k) ∈ K ↔ IsSievePrime p ∧ correctionPoint p k ∈ OpenRectangle z w)
    {x : ℂ} (hx : x ∈ correctionImage K) :
    (∑ u ∈ auxiliaryCorrectionIndices K, analyticOrderNatAt (factor u) x) =
      (K.filter (fun q => correctionPoint q.1 q.2 = x)).card := by
  classical
  have hK' : ∀ q ∈ K, IsSievePrime q.1 := fun q hq => ((hK q.1 q.2).mp hq).1
  have hrewrite : ∀ u ∈ auxiliaryCorrectionIndices K,
      analyticOrderNatAt (factor u) x = if factor u x = 0 then 1 else 0 := by
    intro u hu
    exact factor_natOrder_cases (auxiliaryCorrectionIndices_sievePrimes K u hu) u.2 x
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_boole]
  symm
  refine Finset.card_bij (s := K.filter (fun q : ℕ × ℤ => correctionPoint q.1 q.2 = x))
    (t := (auxiliaryCorrectionIndices K).filter (fun u : ℕ × ℤ => factor u x = 0))
    (fun q _ => ((q.1, 0) : ℕ × ℤ)) ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter] at hq
    exact Finset.mem_filter.mpr ⟨mem_auxiliaryCorrectionIndices (hK' q hq.1),
      hq.2 ▸ factor_zero_at_lattice (hK' q hq.1) q.2⟩
  · intro a ha b hb hEq
    rw [Finset.mem_filter] at ha hb
    have hpa := hK' a ha.1
    have hpb := hK' b hb.1
    have hbase : a.1 = b.1 := by injection hEq
    have hp : IsSievePrime a.1 := hpa
    have hik : a.2 = b.2 := by
      apply correctionPoint_injective hp
      calc correctionPoint a.1 a.2 = x := ha.2
        _ = correctionPoint a.1 b.2 := by rw [← hb.2, ← hbase]
    exact Prod.ext hbase hik
  · intro u hu
    rw [Finset.mem_filter] at hu
    have hp : IsSievePrime u.1 := auxiliaryCorrectionIndices_sievePrimes K u hu.1
    obtain ⟨l, hl⟩ := (factor_zero_iff hp u.2 x).mp hu.2
    have hxOpen := correctionImage_open hK hx
    have hKl : (u.1, l) ∈ K := (hK u.1 l).mpr ⟨hp, by rw [← hl]; exact hxOpen⟩
    refine ⟨(u.1, l), ?_, (auxiliary_index_canonical hu.1).symm⟩
    rw [Finset.mem_filter]
    exact ⟨hKl, hl.symm⟩
