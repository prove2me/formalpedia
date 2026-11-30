-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NormalModelPlace_isIntegrallyClosed_pointLocalRing_1a69f6c56d59
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:47:19.271662+00:00
-- url     : https://prove2.me/submissions/2c643ee8-302f-47bd-a4af-8bdfac00966b

import Mathlib
import Definitions.hex_b6.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StNormalModelPlace
import Definitions.hex_b2.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalModelPlace
import Theorems.hex_f3.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_NormalModelPlace_normalModel_le_ker_8d57a5b36c69

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.NormalModelPlace
variable {n : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)} (M : IndefiniteRowSideFullHecke.ComplexSets.NormalModel J) (w : Fin n ⊕ Fin M.m → ℂ)
namespace GroundTheory.Heights₂.Heights.NormalModelPlace
theorem _root_.solution (hw : w ∈ IndefiniteRowSideFullHecke.ComplexSets.zeroSetIn M.ideal) :
    IsIntegrallyClosed (pointLocalRing M.ideal w) := by
  have := M.isPrime
  have : IsIntegrallyClosed (MvPolynomial (Fin n ⊕ Fin M.m) ℂ ⧸ M.ideal) := M.isIntegrallyClosed
  exact isIntegrallyClosed_of_isLocalization
    (Localization.AtPrime (RingHom.ker (eval w : MvPolynomial (Fin n ⊕ Fin M.m) ℂ →+* ℂ)) ⧸
      M.ideal.map (algebraMap (MvPolynomial (Fin n ⊕ Fin M.m) ℂ)
        (Localization.AtPrime (RingHom.ker (eval w : MvPolynomial (Fin n ⊕ Fin M.m) ℂ →+* ℂ)))))
    (Algebra.algebraMapSubmonoid (MvPolynomial (Fin n ⊕ Fin M.m) ℂ ⧸ M.ideal)
      (RingHom.ker (eval w : MvPolynomial (Fin n ⊕ Fin M.m) ℂ →+* ℂ)).primeCompl)
    (by
      rintro _ ⟨s, hs, rfl⟩
      refine mem_nonZeroDivisors_of_ne_zero fun h => (Ideal.mem_primeCompl_iff.1 hs) (normalModel_le_ker M w hw ?_)
      rw [Ideal.Quotient.algebraMap_eq] at h
      exact Ideal.Quotient.eq_zero_iff_mem.1 h)
end GroundTheory.Heights₂.Heights.NormalModelPlace
