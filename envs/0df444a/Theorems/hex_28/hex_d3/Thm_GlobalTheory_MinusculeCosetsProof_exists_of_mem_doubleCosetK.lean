-- Prove2me | Theorems.hex_28.hex_d3.Thm_GlobalTheory_MinusculeCosetsProof_exists_of_mem_doubleCosetK
-- name    : GlobalTheory.MinusculeCosetsProof.exists_of_mem_doubleCosetK
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:51:32.900472+00:00
-- url     : https://prove2.me/theorems/28d37867-4e35-577c-8ff8-7c02ffff74b6
-- title:
--   Minuscule Cosets Proof: exists of mem double Coset K
-- statement:
--   The Minuscule Cosets Proof construction uses the exists of mem double Coset K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L60-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L60-L64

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

theorem GlobalTheory.MinusculeCosetsProof.exists_of_mem_doubleCosetK {t g : GL (Fin n) F} (hg : g ∈ doubleCosetK O t) :
    ∃ k : GL (Fin n) O,
      latticeOf O g = latticeOf O (Matrix.GeneralLinearGroup.map (algebraMap O F) k * t) := by sorry
