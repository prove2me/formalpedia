-- Prove2me | Theorems.hex_25.hex_f2.Thm_GlobalTheory_MinusculeCosetsProof_mk_eq_of_latticeOf_eq
-- name    : GlobalTheory.MinusculeCosetsProof.mk_eq_of_latticeOf_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:52:02.943445+00:00
-- url     : https://prove2.me/theorems/25f230d2-da31-4296-ae39-fa66a2e95767
-- title:
--   Minuscule Cosets Proof: mk eq of lattice Of eq
-- statement:
--   The Minuscule Cosets Proof construction uses the mk eq of lattice Of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L100-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L100-L118

import Mathlib
import Definitions.hex_a0.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_LatticeCosetUniformizer
import Definitions.hex_65.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOfMemDoubleCosetK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MinusculeCosetsProof
open Matrix IsLocalRing GlobalTheory.IndefiniteRowSideFullHecke.LatticeCosetUniformizer
variable {O F : Type} [CommRing O] [Field F] [Algebra O F] {n : ℕ}

theorem GlobalTheory.MinusculeCosetsProof.mk_eq_of_latticeOf_eq (hinj : Function.Injective (algebraMap O F)) {g g' : GL (Fin n) F}
    (h : latticeOf O g = latticeOf O g') :
    (QuotientGroup.mk g : GL (Fin n) F ⧸ integralGL O F n) = QuotientGroup.mk g' := by sorry
