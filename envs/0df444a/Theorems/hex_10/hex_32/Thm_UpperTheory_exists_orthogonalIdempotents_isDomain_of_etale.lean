-- Prove2me | Theorems.hex_10.hex_32.Thm_UpperTheory_exists_orthogonalIdempotents_isDomain_of_etale
-- name    : UpperTheory.exists_orthogonalIdempotents_isDomain_of_etale
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:39:08.607743+00:00
-- url     : https://prove2.me/theorems/103299d7-0796-5dca-bc14-f0fd6eed6929
-- title:
--   Upper Theory: exists orthogonal Idempotents is Domain of etale
-- statement:
--   The Upper Theory construction uses the exists orthogonal Idempotents is Domain of etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsOrthogonalIdempotentsIsDomainOfEtale.lean#L115-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsOrthogonalIdempotentsIsDomainOfEtale.lean#L115-L129

import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_53.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgClosedFractionRingOfMonicPolynomialsHaveRoo
import Definitions.hex_32.hex_85.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsOrthogonalIdempotentsIsDomainOfEtale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Polynomial

theorem UpperTheory.exists_orthogonalIdempotents_isDomain_of_etale :
    ∀ (T C : Type) [CommRing T] [IsDomain T] [CommRing C] [Algebra T C] [Algebra.Etale T C], GlobalTheory.EtC.AIC T →
      ∃ (n : ℕ) (e : Fin n → C), CompleteOrthogonalIdempotents e ∧ ∀ j, IsDomain (Localization.Away (e j)) := by sorry
