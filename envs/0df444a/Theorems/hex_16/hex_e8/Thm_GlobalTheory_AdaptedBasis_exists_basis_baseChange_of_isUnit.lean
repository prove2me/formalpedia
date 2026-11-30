-- Prove2me | Theorems.hex_16.hex_e8.Thm_GlobalTheory_AdaptedBasis_exists_basis_baseChange_of_isUnit
-- name    : GlobalTheory.AdaptedBasis.exists_basis_baseChange_of_isUnit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:20:06.067041+00:00
-- url     : https://prove2.me/theorems/16e81457-9fd1-42f4-aa6f-2392e22e78dc
-- title:
--   Adapted Basis: exists basis base Change of is Unit
-- statement:
--   The Adapted Basis construction uses the exists basis base Change of is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFreeLagrangianComplement.lean#L7-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFreeLagrangianComplement.lean#L7-L27

import Mathlib
import Definitions.hex_db.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFreeLagrangianComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.AdaptedBasis

theorem GlobalTheory.AdaptedBasis.exists_basis_baseChange_of_isUnit (R : Type) [CommRing R] (P : Type*) [AddCommGroup P]
    [Module R P] [Module.Finite R P] [Module.Projective R P] (g : ℕ) (q : PrimeSpectrum R)
    (hq : Module.rankAtStalk P q = g) :
    ∃ r : R, r ∈ q.asIdeal.primeCompl ∧ ∀ (R' : Type) [CommRing R'] [Algebra R R'],
      IsUnit (algebraMap R R' r) → Nonempty (Module.Basis (Fin g) R' (R' ⊗[R] P)) := by sorry
