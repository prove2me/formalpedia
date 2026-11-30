-- Prove2me | Theorems.hex_0e.hex_65.Thm_GlobalTheory_MinusculeCosetsProof_exists_int_of_latticeOf_le
-- name    : GlobalTheory.MinusculeCosetsProof.exists_int_of_latticeOf_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:51:27.354993+00:00
-- url     : https://prove2.me/theorems/0e65cecc-5273-5429-9d5d-0bb183c7223d
-- title:
--   Minuscule Cosets Proof: exists int of lattice Of le
-- statement:
--   The Minuscule Cosets Proof construction uses the exists int of lattice Of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L83-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L83-L98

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

theorem GlobalTheory.MinusculeCosetsProof.exists_int_of_latticeOf_le {g g' : GL (Fin n) F} (h : latticeOf O g' ≤ latticeOf O g) :
    ∃ A : Matrix (Fin n) (Fin n) O,
      ((g⁻¹ * g' : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) = A.map (algebraMap O F) := by sorry
