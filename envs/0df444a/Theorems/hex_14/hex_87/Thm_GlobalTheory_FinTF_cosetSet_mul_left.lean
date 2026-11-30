-- Prove2me | Theorems.hex_14.hex_87.Thm_GlobalTheory_FinTF_cosetSet_mul_left
-- name    : GlobalTheory.FinTF.cosetSet_mul_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:14:45.930611+00:00
-- url     : https://prove2.me/theorems/14879216-7f45-5cd1-8774-a21a917c59f6
-- title:
--   Fin TF: coset Set mul left
-- statement:
--   The Fin TF construction uses the coset Set mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateEigenSubDegreeEq.lean#L207-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateEigenSubDegreeEq.lean#L207-L216

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_b6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateEigenSubDegreeEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.FinTF
variable {G : Type} [Group G] {W : Type} [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.FinTF.cosetSet_mul_left (Γ K : Subgroup G) (x g : G) (γ : Γ) :
    cosetSet Γ K x ((γ : G) * g) = (fun γ' => γ * γ') '' cosetSet Γ K x g := by sorry
