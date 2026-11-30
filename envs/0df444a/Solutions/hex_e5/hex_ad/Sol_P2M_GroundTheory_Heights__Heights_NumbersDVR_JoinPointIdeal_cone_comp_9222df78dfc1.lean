-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinPointIdeal_cone_comp_9222df78dfc1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T04:39:26.432779+00:00
-- url     : https://prove2.me/submissions/bc6cd338-59fc-4ca4-9e19-0b26f499d9d8

import Mathlib
import Definitions.hex_49.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsJoinPointIdeal
import Definitions.hex_4e.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PJoinPointIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open IndefiniteRowSideFullHecke.NumbersDVR.Bundles (ptIdx ptCoord liftVar joinCoord mcIdeal mcMap)
open GroundTheory.Heights₂.Heights.NumbersDVR.JoinPointIdeal
noncomputable section
variable {K : Type} {ι : K → Type}
variable (R : Type) [CommRing R]
variable (Ω : Type) [Field Ω] [Algebra R Ω]
namespace GroundTheory.Heights₂.Heights.NumbersDVR.JoinPointIdeal
theorem _root_.solution (y : (Σ k, ι k) → Ω) :
    ((tgtEquiv (K := K) Ω : MvPolynomial (K ⊕ Unit) Ω →+* MvPolynomial Unit (MvPolynomial K Ω))).comp
        ((mcMap R (joinCoord y (ptCoord (Ω := Ω))) :
            MvPolynomial (Σ k : K ⊕ Unit, Sum.elim ι ptIdx k) R →ₐ[R] MvPolynomial (K ⊕ Unit) Ω) :
          MvPolynomial (Σ k : K ⊕ Unit, Sum.elim ι ptIdx k) R →+* MvPolynomial (K ⊕ Unit) Ω) =
      (MvPolynomial.map ((pointConeMap R y : MRing ι R →ₐ[R] MvPolynomial K Ω) : MRing ι R →+* _)).comp
        (srcEquiv (ι := ι) R :
          MvPolynomial (Σ k : K ⊕ Unit, Sum.elim ι ptIdx k) R →+* MvPolynomial Unit (MRing ι R)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [tgtEquiv, srcEquiv, mcMap, pointConeMap, MvPolynomial.algebraMap_eq]
  · rintro ⟨(k | ⟨⟩), i⟩
    · simp [tgtEquiv, srcEquiv, mcMap, pointConeMap, joinCoord, joinIdx]
    · simp [tgtEquiv, srcEquiv, mcMap, pointConeMap, joinCoord, joinIdx, ptCoord]
end GroundTheory.Heights₂.Heights.NumbersDVR.JoinPointIdeal
