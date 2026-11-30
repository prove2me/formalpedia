-- Prove2me | Theorems.hex_01.hex_65.Thm_GlobalTheory_KZ_lift_apply_of_mem_admissibleSubalgebra
-- name    : GlobalTheory.KZ.lift_apply_of_mem_admissibleSubalgebra
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:03:36.604856+00:00
-- url     : https://prove2.me/theorems/01658fab-9d8d-40ac-9bfd-ededa848432f
-- title:
--   KZ: lift apply of mem admissible Subalgebra
-- statement:
--   The KZ construction uses the lift apply of mem admissible Subalgebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/LiftApplyOfMemAdmissibleSubalgebra.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/LiftApplyOfMemAdmissibleSubalgebra.lean#L30-L37

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix
open GlobalTheory GlobalTheory.KZ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.KZ.lift_apply_of_mem_admissibleSubalgebra {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {N l : ℕ}
    {f : Letter → Module.End R M} {lam : Letter → R} {x : M} (hx : ∀ T, admitted N l T → f T x = lam T • x)
    {P : FreeAlgebra R Letter} (hP : P ∈ admissibleLettersSubalgebra R N l) :
    FreeAlgebra.lift R f P x = FreeAlgebra.lift R lam P • x := by sorry
