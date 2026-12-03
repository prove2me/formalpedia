-- Prove2me | Theorems.hex_37.hex_de.Thm_GlobalTheory_KeyOriginEnlarge_atPrime_isDomain_isIntegrallyClosed_isNoetherian_injective
-- name    : GlobalTheory.KeyOriginEnlarge.atPrime_isDomain_isIntegrallyClosed_isNoetherian_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:21:03.25982+00:00
-- url     : https://prove2.me/theorems/37de02ad-a71b-590e-b02f-464e5476ae6a
-- title:
--   Key Origin Enlarge: at Prime is Domain is Integrally Closed is Noetherian injective
-- statement:
--   The Key Origin Enlarge construction uses the at Prime is Domain is Integrally Closed is Noetherian injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralClosureEtaleAtOfHeightLeOnePurity.lean#L19-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralClosureEtaleAtOfHeightLeOnePurity.lean#L19-L40

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIffEtaleAt
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_b5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CyclicTorsorEtale
import Definitions.hex_c1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularHeightOneLocalization
import Definitions.hex_00.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteOverBase
import Definitions.hex_1c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegrallyClosedInClosureLocalizationStatement
import Definitions.hex_d2.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAtPrimeOfRegularOfIsIntegrallyClosedInStatement
import Definitions.hex_67.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureEtaleAtOfHeightLeOnePurity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
noncomputable section
open GlobalTheory GlobalTheory.KeyOriginEnlarge

theorem GlobalTheory.KeyOriginEnlarge.atPrime_isDomain_isIntegrallyClosed_isNoetherian_injective : ∀ (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    (EA : Type) [CommRing EA] [Algebra (Polynomial A) EA] [Algebra A EA]
    [IsScalarTower A (Polynomial A) EA] [Algebra.Etale (Polynomial A) EA]
    (QA : Ideal EA) [QA.IsPrime],
    IsDomain (Localization.AtPrime QA) ∧ IsIntegrallyClosed (Localization.AtPrime QA) ∧
      IsNoetherianRing (Localization.AtPrime QA) ∧
      Function.Injective (algebraMap A (Localization.AtPrime QA)) := by sorry
