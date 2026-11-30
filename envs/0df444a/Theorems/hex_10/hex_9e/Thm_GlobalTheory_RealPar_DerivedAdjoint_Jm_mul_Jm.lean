-- Prove2me | Theorems.hex_10.hex_9e.Thm_GlobalTheory_RealPar_DerivedAdjoint_Jm_mul_Jm
-- name    : GlobalTheory.RealPar.DerivedAdjoint.Jm_mul_Jm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:14:12.216686+00:00
-- url     : https://prove2.me/theorems/109e8b1b-c975-4ca2-85ed-934ad0b4e0c0
-- title:
--   Derived Adjoint: Jm mul Jm
-- statement:
--   The Derived Adjoint construction uses the Jm mul Jm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivedAdjoint.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivedAdjoint.lean#L19-L23

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Matrix
noncomputable section
open GlobalTheory GlobalTheory.RealPar GlobalTheory.RealPar.DerivedAdjoint
variable {p q : ℕ}

theorem GlobalTheory.RealPar.DerivedAdjoint.Jm_mul_Jm (p q : ℕ) : Jm p q * Jm p q = 1 := by sorry
