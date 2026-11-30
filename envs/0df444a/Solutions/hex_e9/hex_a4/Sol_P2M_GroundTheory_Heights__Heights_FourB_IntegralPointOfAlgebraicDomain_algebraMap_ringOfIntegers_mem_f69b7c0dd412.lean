-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_IntegralPointOfAlgebraicDomain_algebraMap_ringOfIntegers_mem_f69b7c0dd412
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:42:00.341656+00:00
-- url     : https://prove2.me/submissions/213a7533-697a-4f4f-aaa4-518b545268e8

import Mathlib
import Definitions.hex_cc.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsIntegralPointAlgebraic
import Definitions.hex_72.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_NormLeOneIffIsIntegralElemOfEquiv
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_f1.hex_80.Def_GroundTheory_GlobalFields_CompletionAtPlace
import Definitions.hex_68.hex_cd.Def_GroundTheory_GlobalFields_CompletionAtPlace_Integers
import Definitions.hex_69.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PIntegralPointOfAlgebraicDomain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ValuativeRel
noncomputable section
open GroundTheory.Heights₂.Heights.FourB.IntegralPointOfAlgebraicDomain
variable {K : Type*} [Field K] {S : Type*} [CommRing S]
  [Algebra S K] [IsFractionRing S K] (M : Ideal S) [M.IsMaximal]
namespace GroundTheory.Heights₂.Heights.FourB.IntegralPointOfAlgebraicDomain
theorem _root_.solution [NumberField K] (B : ValuationSubring K) (x : 𝓞 K) :
    algebraMap (𝓞 K) K x ∈ B := by
  have h : IsIntegral B (algebraMap (𝓞 K) K x) := (RingOfIntegers.isIntegral_coe x).tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  rw [← hy]
  exact y.2
end GroundTheory.Heights₂.Heights.FourB.IntegralPointOfAlgebraicDomain
