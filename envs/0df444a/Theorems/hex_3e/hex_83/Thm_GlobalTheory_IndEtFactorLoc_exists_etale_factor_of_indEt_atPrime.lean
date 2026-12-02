-- Prove2me | Theorems.hex_3e.hex_83.Thm_GlobalTheory_IndEtFactorLoc_exists_etale_factor_of_indEt_atPrime
-- name    : GlobalTheory.IndEtFactorLoc.exists_etale_factor_of_indEt_atPrime
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:26:07.836914+00:00
-- url     : https://prove2.me/theorems/3e83385f-d8c2-5d63-b1f9-9777ff9cb1af
-- title:
--   Ind Et Factor Loc: exists etale factor of ind Et at Prime
-- statement:
--   The Ind Et Factor Loc construction uses the exists etale factor of ind Et at Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleFactorOfIndEtAtPrime.lean#L18-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleFactorOfIndEtAtPrime.lean#L18-L92

import Mathlib
import Definitions.hex_a4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFibMapAlgebraMap
import Definitions.hex_81.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleFactorOfIndEt
import Definitions.hex_28.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleModelOfIsColimit
import Definitions.hex_e7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIndEtaleOfIsLocalization
import Definitions.hex_9e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleFactorOfIndEtAtPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndEtFactorLoc

theorem GlobalTheory.IndEtFactorLoc.exists_etale_factor_of_indEt_atPrime : ∀ (R O : Type) [CommRing R] [CommRing O] [Algebra R O] (P : Ideal R) [P.IsPrime]
    (φ : Localization.AtPrime P →+* O), φ.comp (algebraMap R _) = algebraMap R O →
    GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale φ →
    ∀ (Z : Type) [CommRing Z] [Algebra R Z] [Algebra.FinitePresentation R Z] (g : Z →ₐ[R] O),
    ∃ (W : Type) (_ : CommRing W) (_ : Algebra R W) (_ : Algebra.Etale R W)
      (u : Z →ₐ[R] W) (v : W →ₐ[R] O), v.comp u = g := by sorry
