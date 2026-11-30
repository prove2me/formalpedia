-- Prove2me | solution 1 for GlobalTheory.Proof.SemisimpleRepresentationIntegralConjugate.Realised.sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:53:47.685734+00:00
-- url     : https://prove2.me/submissions/d630901d-7543-49ea-a093-1cce6c71521b

import Mathlib
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_39.hex_f4.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DeterminantInTorus
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseChangeInertUnramified
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dd.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsComplDescCompl
import Definitions.hex_c0.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolarizedGaloisRep
import Theorems.hex_db.hex_57.Thm_GlobalTheory_Proof_SemisimpleRepresentationIntegralConjugate_exists_sum_rep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.SemisimpleRepresentationIntegralConjugate
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.DeterminantInTorus
open scoped Pointwise Matrix
variable (D : D7)
variable (i : D.nd.Loc)
variable {D i}
namespace GlobalTheory.Proof.SemisimpleRepresentationIntegralConjugate
namespace Realised
theorem _root_.solution {m m' : ℕ} {L L' : ∀ w, D.naut.LP w} (h : Realised D i m L) (h' : Realised D i m' L') :
    Realised D i (m + m') fun w => D.naut.lpSum (L w) (L' w) := by
  obtain ⟨r, c, s, f⟩ := h
  obtain ⟨r', c', s', f'⟩ := h'
  obtain ⟨ρ, cρ, sρ, hρ⟩ := exists_sum_rep r r' c c' s s'
  refine ⟨ρ, cρ, sρ, fun w hw hu B σ hB hσ => ?_⟩
  obtain ⟨u, u'⟩ := (D.naut.unr_sum _ _).1 hu
  rw [hρ, Polynomial.map_mul, f w hw u B σ hB hσ, f' w hw u' B σ hB hσ, galPol, galPol, galPol,
    D.naut.lpTw_sum, D.naut.frobEig_sum _ _ ((D.naut.unr_tw _ _).2 u) ((D.naut.unr_tw _ _).2 u'),
    Multiset.map_add, Multiset.prod_add]
end Realised
end GlobalTheory.Proof.SemisimpleRepresentationIntegralConjugate
