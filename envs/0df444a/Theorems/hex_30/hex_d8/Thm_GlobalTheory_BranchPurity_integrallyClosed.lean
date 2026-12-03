-- Prove2me | Theorems.hex_30.hex_d8.Thm_GlobalTheory_BranchPurity_integrallyClosed
-- name    : GlobalTheory.BranchPurity.integrallyClosed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T01:43:12.397411+00:00
-- url     : https://prove2.me/theorems/30d84b5c-95bc-5ac3-8591-eeec43093d74
-- title:
--   Branch Purity: integrally Closed
-- statement:
--   The Branch Purity construction uses the integrally Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleOfEtaleHeightOneOfRegularLocalRing.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleOfEtaleHeightOneOfRegularLocalRing.lean#L28-L31

import Mathlib
import Definitions.hex_fe.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfEtaleAtHeightOnePrimes
import Definitions.hex_c8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOfIsIntegrallyClosed
import Definitions.hex_4a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtPrimeTensorIsDomainIsIntegrallyClosedFaithfulS
import Definitions.hex_cf.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalizationAtPrimeOfHeightOne
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOfEtalePuncturedStatement
import Definitions.hex_ea.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleFractionFieldOfEtaleHeightOne
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_c3.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsRegularLocalRingOfFlatOfMapEqMaximalIdeal
import Definitions.hex_ef.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfEtaleHeightOneOfRegularLocalRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.BranchPurity

theorem GlobalTheory.BranchPurity.integrallyClosed (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (hR : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R) : IsIntegrallyClosed R := by sorry
