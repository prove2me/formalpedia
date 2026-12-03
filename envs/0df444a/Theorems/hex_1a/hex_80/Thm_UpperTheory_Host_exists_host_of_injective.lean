-- Prove2me | Theorems.hex_1a.hex_80.Thm_UpperTheory_Host_exists_host_of_injective
-- name    : UpperTheory.Host.exists_host_of_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:36:48.076551+00:00
-- url     : https://prove2.me/theorems/1a80e8e3-a787-5504-8a6d-b7094601a66b
-- title:
--   Host: exists host of injective
-- statement:
--   The Host construction uses the exists host of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/ExistsHost.lean#L98-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/ExistsHost.lean#L98-L174

import Mathlib
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_00.hex_6c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField
open scoped Pointwise

theorem UpperTheory.Host.exists_host_of_injective (R : Ranks) (hinj : Function.Injective R.h) (ho : R.o ^ 64 ≤ 2 ^ R.e) (he : 2 ≤ R.e)
    (B N : ℕ) (TT : Finset R.A) :
    ∃ H : Host R, H.splitBound = B ∧ N < H.q ∧ N < H.d ∧ H.ccK = ⊤ ∧ H.TT = TT ∧ H.QS = 2 ^ (R.e + 2) := by sorry
