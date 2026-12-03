-- Prove2me | Theorems.hex_15.hex_b3.Thm_GlobalTheory_PurityProd_etale_integralClosure_of_isArtinianRing
-- name    : GlobalTheory.PurityProd.etale_integralClosure_of_isArtinianRing
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T03:48:37.290569+00:00
-- url     : https://prove2.me/theorems/15b3780f-6de5-5b6f-85c7-5115223a4673
-- title:
--   Purity Prod: etale integral Closure of is Artinian Ring
-- statement:
--   The Purity Prod construction uses the etale integral Closure of is Artinian Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleIntegralClosureOfIsArtinianRing.lean#L44-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleIntegralClosureOfIsArtinianRing.lean#L44-L133

import Mathlib
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_1c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfEtaleHeightOneOfRegularLocalRingStatement
import Definitions.hex_ef.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIntegralPi
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleIntegralClosureOfIsArtinianRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PurityProd

theorem GlobalTheory.PurityProd.etale_integralClosure_of_isArtinianRing : ∀ (A E : Type) [CommRing A] [IsRegularLocalRing A]
    [CommRing E] [Algebra A E], IsReduced E → IsArtinianRing E → NoZeroSMulDivisors A E →
    Module.Finite A (integralClosure A E) →
    (∀ (q : Ideal A) [q.IsPrime], q.height ≤ 1 → Algebra.Etale (Localization.AtPrime q)
      (TensorProduct A (Localization.AtPrime q) (integralClosure A E))) →
    Algebra.Etale A (integralClosure A E) := by sorry
