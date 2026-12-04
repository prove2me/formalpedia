-- Prove2me | Theorems.hex_40.hex_8a.Thm_UpperTheory_Host_withTop_ccK
-- name    : UpperTheory.Host.withTop_ccK
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:03:19.306255+00:00
-- url     : https://prove2.me/theorems/408a22cb-e5dc-5ccf-8ec7-8a7ba71ef872
-- title:
--   Host: with Top cc K
-- statement:
--   The Host construction uses the with Top cc K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/ExistsHost.lean#L37-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/ExistsHost.lean#L37-L37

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

theorem UpperTheory.Host.withTop_ccK {R : Ranks} (H : Host R) : (withTop H).ccK = ⊤ := by sorry
