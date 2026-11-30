-- Prove2me | Theorems.hex_24.hex_a7.Thm_GlobalTheory_MinusculeCosetsProof_exists_range_eq
-- name    : GlobalTheory.MinusculeCosetsProof.exists_range_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:51:36.987163+00:00
-- url     : https://prove2.me/theorems/24a7f174-0d8a-5f04-aaab-ba3af22f9ce3
-- title:
--   Minuscule Cosets Proof: exists range eq
-- statement:
--   The Minuscule Cosets Proof construction uses the exists range eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L183-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L183-L204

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
variable [IsLocalRing O]

theorem GlobalTheory.MinusculeCosetsProof.exists_range_eq {K : Type} [Field K] (D : Matrix (Fin n) (Fin n) K)
    (U : Submodule K (Fin n → K)) (hU : Module.finrank K U = D.rank) :
    ∃ M : Matrix (Fin n) (Fin n) K, IsUnit M.det ∧ LinearMap.range (M * D).mulVecLin = U := by sorry
