-- Prove2me | Theorems.hex_30.hex_b4.Thm_GlobalTheory_KZ_H3_coef_of_inv
-- name    : GlobalTheory.KZ.H3.coef_of_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:31:30.887796+00:00
-- url     : https://prove2.me/theorems/30b40084-d014-446f-bc7f-b9e09b08cbff
-- title:
--   H3: coef of inv
-- statement:
--   The H3 construction uses the coef of inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BinaryFormCoeffOfGamma1CapGamma0Invariant.lean#L10-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BinaryFormCoeffOfGamma1CapGamma0Invariant.lean#L10-L35

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_8b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BinaryMonomialDegreeSubstExpansion
import Definitions.hex_1a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraicTowerKhatPadicSmulTorsionFreeStatement
import Definitions.hex_28.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HomogeneousPolyCoeffEqZero
import Definitions.hex_66.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BinaryFormCoeffOfGamma1CapGamma0Invariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct

theorem GlobalTheory.KZ.H3.coef_of_inv : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime], [IsAlgClosed Ω] → ∀ (N w : ℕ) (b : X.Fn l) (c : Fin (w + 1) → X.Khat l), (∀ u, b u = ∑ i : Fin (w + 1), (u 0 ^ (i : ℕ) * u 1 ^ (w - (i : ℕ))) • c i) → ∀ γ ∈ Gam N l, X.act l (γ : Matrix (Fin 2) (Fin 2) ℤ) b = b → ∀ i, c i = ∑ k, (cf w (γ : Matrix (Fin 2) (Fin 2) ℤ) i k : ℤ_[l]) • X.kmap l (X.sl (ofSL γ)).toRingEquiv (c k) := by sorry
