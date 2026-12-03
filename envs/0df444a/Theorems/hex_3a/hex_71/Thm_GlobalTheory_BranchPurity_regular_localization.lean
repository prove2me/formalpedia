-- Prove2me | Theorems.hex_3a.hex_71.Thm_GlobalTheory_BranchPurity_regular_localization
-- name    : GlobalTheory.BranchPurity.regular_localization
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T01:43:18.894098+00:00
-- url     : https://prove2.me/theorems/3a71b010-6144-52dc-a623-acfdcb063578
-- title:
--   Branch Purity: regular localization
-- statement:
--   The Branch Purity construction uses the regular localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleOfEtaleHeightOneOfRegularLocalRing.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleOfEtaleHeightOneOfRegularLocalRing.lean#L20-L26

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

theorem GlobalTheory.BranchPurity.regular_localization (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (hR : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R) (p : Ideal R) [p.IsPrime] :
    ((maximalIdeal (Localization.AtPrime p)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (Localization.AtPrime p) := by sorry
