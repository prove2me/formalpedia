-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_monomial_not_mem_of_isMultiHomog_fea45bbe08d2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:56:08.752576+00:00
-- url     : https://prove2.me/submissions/86b27f13-8f3f-4be3-ac35-f5cba813a8e3

import Mathlib
import Definitions.hex_43.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocMaxCut
import Definitions.hex_57.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingInj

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
noncomputable section
universe u
variable {R : Type*} [CommRing R] {K : Type} [DecidableEq K] {ι : K → Type} {J : Type}
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution {Q : Ideal (MRing (extIdx ι J) R)} (hQ : Q.IsPrime)
    (hrel : IsRelevant Q) {F : MRing (extIdx ι J) R} {b : Option K → ℕ} (hF : IsMultiHomog F b)
    (hF0 : F ≠ 0) : ∃ M : MRing (extIdx ι J) R, IsMultiHomog M b ∧ M ∉ Q := by
  classical
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero hF0
  choose i hi using hrel
  let e := Finsupp.mapDomain (fun v : Σ o, extIdx ι J o => (⟨v.1, i v.1⟩ : Σ o, extIdx ι J o)) d
  refine ⟨monomial e 1, isWeightedHomogeneous_monomial _ _ _ ?_, fun hmem => ?_⟩
  · rw [← hF hd]
    change Finsupp.linearCombination ℕ _ e = Finsupp.linearCombination ℕ _ d
    rw [Finsupp.linearCombination_mapDomain]
    rfl
  · have hmon : (monomial e 1 : MRing (extIdx ι J) R) ∈ Q.primeCompl := by
      rw [monomial_eq, map_one, one_mul, Finsupp.prod]
      refine prod_mem fun v hv => pow_mem ?_ _
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv)
      exact hi w.1
    exact hmon hmem
end GroundTheory.Heights₂.Heights.NumbersDVR
