-- Prove2me | Theorems.hex_38.hex_ab.Thm_GlobalTheory_DenominatorExistenceTwistedOperators_exists_prime_to_part
-- name    : GlobalTheory.DenominatorExistenceTwistedOperators.exists_prime_to_part
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:31:09.33148+00:00
-- url     : https://prove2.me/theorems/38abee2a-870c-441b-b5b9-e66b6086c41c
-- title:
--   Denominator Existence Twisted Operators: exists prime to part
-- statement:
--   The Denominator Existence Twisted Operators construction uses the exists prime to part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsSmulMemSupLattice.lean#L14-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsSmulMemSupLattice.lean#L14-L32

import Definitions.hex_bc.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_GramCEqTranspose
import Definitions.hex_86.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSmulMemSupLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.IndefR.Arith
open GlobalTheory GlobalTheory.DenominatorExistenceTwistedOperators

theorem GlobalTheory.DenominatorExistenceTwistedOperators.exists_prime_to_part {R : Type} [CommRing R] [IsDedekindDomain R] (p : HeightOneSpectrum R) (d : R)
    (hd : d ≠ 0) : ∃ s ∉ p.asIdeal, ∀ q : HeightOneSpectrum R, q ≠ p → ∃ t ∉ q.asIdeal, ∃ u, t * s = u * d := by sorry
