-- Prove2me | Theorems.hex_07.hex_13.Thm_P2M_GlobalTheory_K4_rowSection_neg_e__d94cdb1c341e
-- name    : P2M_GlobalTheory_K4_rowSection_neg_e__d94cdb1c341e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T15:48:40.308495+00:00
-- url     : https://prove2.me/theorems/07137034-9f9a-563d-a9a3-0eff102162f2
-- title:
--   P2 M Global Theory K4 row Section neg e  d94cdb1c341e: P2 M Global Theory K4 row Section neg e  d94cdb1c341e
-- statement:
--   The P2 M Global Theory K4 row Section neg e  d94cdb1c341e construction uses the P2 M Global Theory K4 row Section neg e  d94cdb1c341e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/LiftSLMapMulInvMem.lean#L85-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/LiftSLMapMulInvMem.lean#L85-L86

import Mathlib
import Definitions.hex_46.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftSL
import Definitions.hex_85.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpecialLinearGroupIntMapZmodSurjective
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_ce.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftSLMapMulInvMem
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

theorem P2M_GlobalTheory_K4_rowSection_neg_e__d94cdb1c341e (l : ℕ) [Fact l.Prime] (u : Fin 2 → ℤ_[l]) : (![0, -1] : Fin 2 → ℤ_[l]) ⬝ᵥ u = -u 1 := by sorry

alias «GlobalTheory».«K4».«rowSection_neg_e₂» := P2M_GlobalTheory_K4_rowSection_neg_e__d94cdb1c341e
