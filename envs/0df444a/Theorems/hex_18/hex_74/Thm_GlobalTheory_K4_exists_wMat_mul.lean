-- Prove2me | Theorems.hex_18.hex_74.Thm_GlobalTheory_K4_exists_wMat_mul
-- name    : GlobalTheory.K4.exists_wMat_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T17:03:25.372155+00:00
-- url     : https://prove2.me/theorems/18747b00-6ca7-5cef-a3bf-d8ef206df82a
-- title:
--   K4: exists w Mat mul
-- statement:
--   The K4 construction uses the exists w Mat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ActWBOfInvariant.lean#L87-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ActWBOfInvariant.lean#L87-L118

import Mathlib
import Definitions.hex_85.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CycMOfNot
import Definitions.hex_b2.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsScalarTowerMdlOm
import Definitions.hex_ce.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftSLMapMulInvMem
import Definitions.hex_68.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlMulToRingEquiv
import Definitions.hex_a1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ActWBOfInvariant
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV
open GlobalTheory GlobalTheory.K4
open GlobalTheory.KZ GlobalTheory.Ord2
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.K4.exists_wMat_mul {l N : ℕ} [NeZero N] (h : Nat.Coprime l N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gam N l) :
    ∃ γ' ∈ Gam N l, wMat l N * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (γ' : Matrix (Fin 2) (Fin 2) ℤ) * wMat l N := by sorry
