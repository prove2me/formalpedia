-- Prove2me | Theorems.hex_3d.hex_22.Thm_GlobalTheory_T_conj_unitary_of_same_hermitianMultiplicationModel
-- name    : GlobalTheory.T.conj_unitary_of_same_hermitianMultiplicationModel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:03:54.645829+00:00
-- url     : https://prove2.me/theorems/3d22b28c-c2c2-5d6f-9275-a9400ecd6265
-- title:
--   T: conj unitary of same hermitian Multiplication Model
-- statement:
--   The T construction uses the conj unitary of same hermitian Multiplication Model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjUnitaryOfSameHermitianMultiplicationModelStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjUnitaryOfSameHermitianMultiplicationModelStatement.lean#L8-L9

import Mathlib
import Definitions.hex_8b.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjUnitaryOfSameHermitianMultiplicationModel
import Mathlib
import Definitions.hex_31.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjRelEquiv
import Definitions.hex_36.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjUnitaryOfSameHermitianMultiplicationModelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.conj_unitary_of_same_hermitianMultiplicationModel : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w : Pl E), ¬ IsSplitAt w → ∀ (K : GlobalTheory.UnitLemma.UQ) (e : K.E ≃+* w.adicCompletion E) (B : GlobalTheory.UnitLemma.InvAlg K) (u x : B.A) (n : ℕ) (γ γ' : GLw n w), IsModel w e B u x γ → IsModel w e B u x γ' → ∃ y ∈ UL n w, γ' = y⁻¹ * γ * y := by sorry
