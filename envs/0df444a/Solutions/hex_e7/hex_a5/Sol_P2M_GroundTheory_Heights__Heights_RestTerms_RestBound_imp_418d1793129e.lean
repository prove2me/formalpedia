-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_RestTerms_RestBound_imp_418d1793129e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:23:59.495277+00:00
-- url     : https://prove2.me/submissions/b57118ad-79d9-4494-9d42-c176b2591eb3

import Mathlib
import Definitions.hex_be.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_DegPolynomialIsHomogeneous
import Definitions.hex_3e.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_FlagIntegralRealTransferOfSyzygy
import Definitions.hex_a5.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_StaircaseIsHomogeneous
import Definitions.hex_51.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_RestAt
import Theorems.hex_4f.hex_82.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestBoundEq_core_44f39e587f33
import Theorems.hex_34.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_degreePolynomial_first_99821be0665a
import Theorems.hex_9c.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_degreePolynomial_last_c5eb8f957917
import Theorems.hex_19.hex_98.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_restPolynomial_first_670252fabec5
import Theorems.hex_d5.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_restPolynomial_last_02bc100292b7
import Theorems.hex_03.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_smallPowerSum_first_349a4d00b92e
import Theorems.hex_d8.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_smallPowerSum_last_07f068e6fede


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.RestTerms
open MvPolynomial Finset
noncomputable section
namespace GroundTheory.Heights₂.Heights.RestTerms
namespace RestBound
theorem _root_.solution : RestBound.Statement → IndefiniteRowSideFullHecke.RestTerms.RestBound.Statement := by
  intro hA f j k hf hj hk bot _hsmall I hI vol hvol P _hP B₀ hB₀ σ Q hQ
  cases bot with
  | false =>
    exact RestBoundEq.core hA f j k j k .first false rfl hf hj hk hj hk
      (rootRingToReal_smallPowerSum_first f j k) (rootRingToReal_restPolynomial_first f j k)
      (rootRingToReal_degreePolynomial_first f j k) (by unfold IndefiniteRowSideFullHecke.RestTerms.nDim; ring)
      I hI vol hvol P B₀ hB₀ σ Q hQ
  | true =>
    exact RestBoundEq.core hA f k j j k .last true (Nat.add_comm k j) hf hk hj hj hk
      (rootRingToReal_smallPowerSum_last f k j) (rootRingToReal_restPolynomial_last f k j)
      (rootRingToReal_degreePolynomial_last f k j) (by unfold IndefiniteRowSideFullHecke.RestTerms.nDim; ring)
      I hI vol hvol P B₀ hB₀ σ Q hQ
end RestBound
end GroundTheory.Heights₂.Heights.RestTerms
