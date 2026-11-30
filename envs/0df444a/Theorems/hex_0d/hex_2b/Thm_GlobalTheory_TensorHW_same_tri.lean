-- Prove2me | Theorems.hex_0d.hex_2b.Thm_GlobalTheory_TensorHW_same_tri
-- name    : GlobalTheory.TensorHW.same_tri
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T09:02:19.57195+00:00
-- url     : https://prove2.me/theorems/0d2b4d07-e989-482c-a9de-52e2009ec0ff
-- title:
--   Tensor HW: same tri
-- statement:
--   The Tensor HW construction uses the same tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightTensor.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightTensor.lean#L20-L25

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory GlobalTheory.TensorHW
variable {p q : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.TensorHW.same_tri {a b : Ix p q} (h : sameBlock a b) : a = b ∨ posC a b ∨ posC b a := by sorry
