-- Prove2me | solution 1 for LastDigitPaper.Moments.exists_auxiliary_logDeriv_factorization
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T18:47:24.703574+00:00
-- url     : https://prove2.me/submissions/bc5e5cb5-fdd3-4b3c-90c5-d33db1d48597

import Mathlib
import Definitions.hex_4d.hex_53.Def_Paper_ContourDefs_Defs
import Definitions.hex_8e.hex_f2.Def_Paper_Moments_Defs
import Theorems.hex_5a.hex_1c.Thm_LastDigitPaper_Moments_analyticAt_factorProd
import Theorems.hex_a4.hex_94.Thm_LastDigitPaper_Moments_logDeriv_pow_mul_local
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









































lemma factorProd_nonzero_at_two {K : Finset (ℕ × ℤ)}
    (hK : ∀ q ∈ K, IsSievePrime q.1) : (∏ q ∈ K, factor q (2 : ℂ)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro q hq
  rw [factor, Complex.cpow_neg, Complex.cpow_two]
  have hp := hK q hq
  rcases hp with h | h | h <;> simp [h] <;> norm_num

lemma auxiliary_nonzero_at_two {K : Finset (ℕ × ℤ)}
    (hK : ∀ q ∈ K, IsSievePrime q.1) : auxiliary K (2 : ℂ) ≠ 0 := by
  have hz := riemannZeta_ne_zero_of_one_le_re (s := (2 : ℂ)) (by norm_num)
  have hz1 : riemannZeta₁ (2 : ℂ) ≠ 0 := by
    rw [riemannZeta_eq_inv_sub_mul (s := (2 : ℂ)) (by norm_num)] at hz
    intro hzero
    have hfinal := hz
    rw [hzero, mul_zero] at hfinal
    exact hfinal rfl
  exact mul_ne_zero hz1 (factorProd_nonzero_at_two hK)

lemma analyticAt_auxiliary {K : Finset (ℕ × ℤ)}
    (hK : ∀ q ∈ K, IsSievePrime q.1) (s : ℂ) :
    AnalyticAt ℂ (auxiliary K) s :=
  (differentiable_riemannZeta₁.analyticAt s).mul (analyticAt_factorProd hK s)

lemma auxiliary_no_local_zero {K : Finset (ℕ × ℤ)}
    (hK : ∀ q ∈ K, IsSievePrime q.1) (s : ℂ) :
    ¬ ∀ᶠ y in 𝓝 s, auxiliary K y = 0 := by
  intro hzero
  have hfreq : ∃ᶠ y in 𝓝[≠] s, auxiliary K y = 0 :=
    (hzero.filter_mono nhdsWithin_le_nhds).frequently
  have hglobal : AnalyticOnNhd ℂ (auxiliary K) Set.univ := fun x _ => analyticAt_auxiliary hK x
  have hall := hglobal.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (Set.mem_univ s) hfreq
  exact auxiliary_nonzero_at_two hK (hall (Set.mem_univ (2 : ℂ)))

lemma auxiliary_order_ne_top {K : Finset (ℕ × ℤ)}
    (hK : ∀ q ∈ K, IsSievePrime q.1) (s : ℂ) :
    analyticOrderAt (auxiliary K) s ≠ ⊤ := by
  intro htop
  apply auxiliary_no_local_zero hK s
  simpa [analyticOrderAt, analyticAt_auxiliary hK s] using htop





























































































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

lemma solution {K : Finset (ℕ × ℤ)}
    (hK : ∀ q ∈ K, IsSievePrime q.1) (x : ℂ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧ g x ≠ 0 ∧
      (fun s => logDeriv (auxiliary K) s) =ᶠ[𝓝[≠] x]
        (fun s => (analyticOrderNatAt (auxiliary K) x : ℂ) / (s - x) + logDeriv g s) := by
  obtain ⟨g, hg, hgne, hfac⟩ :=
    (analyticAt_auxiliary hK x).analyticOrderNatAt_eq_iff (auxiliary_order_ne_top hK x) |>.mp rfl
  refine ⟨g, hg, hgne, ?_⟩
  refine ((logDeriv_congr_nhds hfac).filter_mono
    (nhdsWithin_le_nhds (s := {x}ᶜ))).trans ?_
  filter_upwards [(hg.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.eventually_ne hgne).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s hsa hgs hsx
  have hz : s - x ≠ 0 := by simpa [sub_eq_zero] using hsx
  have hdg : DifferentiableAt ℂ g s := hsa.differentiableAt
  have hsub : DifferentiableAt ℂ (fun w : ℂ => w - x) s :=
    (differentiableAt_id (x := s)).sub_const x
  simpa only [smul_eq_mul] using logDeriv_pow_mul_local hz hgs hdg
