-- Prove2me | Theorems.hex_17.hex_c7.Thm_P2M_GlobalTheory_T_etale_localization_atPrime_tensor_of_etale_away__b3667196ee94
-- name    : P2M_GlobalTheory_T_etale_localization_atPrime_tensor_of_etale_away__b3667196ee94
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:13:01.051152+00:00
-- url     : https://prove2.me/theorems/17c7368c-6b2d-5996-bf8d-f46e190a44e1
-- title:
--   P2 M Global Theory T etale localization at Prime tensor of etale away  b3667196ee94: P2 M Global Theory T etale localization at Prime tensor of etale away  b3667196ee94
-- statement:
--   The P2 M Global Theory T etale localization at Prime tensor of etale away  b3667196ee94 construction uses the P2 M Global Theory T etale localization at Prime tensor of etale away  b3667196ee94 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleLocalizationAtPrimeTensorOfEtaleAwayStatement.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleLocalizationAtPrimeTensorOfEtaleAwayStatement.lean#L14-L18

import Mathlib
import Definitions.hex_a2.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalizationAtPrimeTensorOfEtaleAway
import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIffEtaleAt
import Definitions.hex_63.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZmodTorsorExistsPointFiniteSeparable
import Definitions.hex_6e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalizationAtPrimeIsDomainIsIntegrallyClos
import Definitions.hex_8f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalizationAtPrimeTensorOfEtaleAwayStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_etale_localization_atPrime_tensor_of_etale_away__b3667196ee94 : ∀ (R C : Type) [CommRing R] [CommRing C] [Algebra R C] (b : R),
    Algebra.Etale R (Localization.Away (algebraMap R C b)) →
    ∀ (P : Ideal R) [P.IsPrime], b ∉ P →
      Algebra.Etale (Localization.AtPrime P) (TensorProduct R (Localization.AtPrime P) C) := by sorry

alias «GlobalTheory».«T».«etale_localization_atPrime_tensor_of_etale_away'» := P2M_GlobalTheory_T_etale_localization_atPrime_tensor_of_etale_away__b3667196ee94
