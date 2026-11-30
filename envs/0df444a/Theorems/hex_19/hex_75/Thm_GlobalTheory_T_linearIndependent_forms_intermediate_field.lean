-- Prove2me | Theorems.hex_19.hex_75.Thm_GlobalTheory_T_linearIndependent_forms_intermediate_field
-- name    : GlobalTheory.T.linearIndependent_forms_intermediate_field
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:31:16.14949+00:00
-- url     : https://prove2.me/theorems/19755d27-25a4-5eb5-8b59-ca42bdaa7fd5
-- title:
--   T: linear Independent forms intermediate field
-- statement:
--   The T construction uses the linear Independent forms intermediate field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinearIndependentFormsIntermediateFieldStatement.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinearIndependentFormsIntermediateFieldStatement.lean#L7-L12

import Mathlib
import Definitions.hex_c1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentFormsIntermediateField
import Mathlib
import Definitions.hex_2a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentFormsIntermediateFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.linearIndependent_forms_intermediate_field : ∀ (Ks L0 L WL : Type) [Field Ks] [Field L0] [Field L] [Algebra Ks L0] [Algebra L0 L] [Algebra Ks L]
    [IsScalarTower Ks L0 L] [AddCommGroup WL] [Module L WL] [Module Ks WL] [IsScalarTower Ks L WL]
    (WK : Submodule Ks WL) (n : ℕ) (bs : Fin n → WL), (∀ a, bs a ∈ WK) → Submodule.span Ks (Set.range bs) = WK →
    LinearIndependent L bs → ∀ (ι : L0 ⊗[Ks] WK →ₗ[Ks] WL), (∀ (c : L0) (f : WK), ι (c ⊗ₜ[Ks] f) = algebraMap L0 L c • (f : WL)) →
    ∀ (m : ℕ) (x : Fin m → L0 ⊗[Ks] WK), LinearIndependent L0 x → LinearIndependent L (fun a => ι (x a)) := by sorry
