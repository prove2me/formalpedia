-- Prove2me | Theorems.hex_2a.hex_f5.Thm_GlobalTheory_K4_cls_mul
-- name    : GlobalTheory.K4.cls_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T15:33:32.874366+00:00
-- url     : https://prove2.me/theorems/2af52752-43f0-5c5c-9fbd-20268bce50b7
-- title:
--   K4: cls mul
-- statement:
--   The K4 construction uses the cls mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/LiftSLMapMulInvMem.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/LiftSLMapMulInvMem.lean#L32-L35

import Mathlib
import Definitions.hex_46.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftSL
import Definitions.hex_85.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpecialLinearGroupIntMapZmodSurjective
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_ce.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftSLMapMulInvMem
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups Matrix
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.K4
open GlobalTheory.KZ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.K4.cls_mul (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (n : ℕ) (f g : X.Kˣ) :
    X.cls l n (f * g) = X.cls l n f + X.cls l n g := by sorry
