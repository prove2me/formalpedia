-- Prove2me | Theorems.hex_0f.hex_d6.Thm_GlobalTheory_HCF_FormsSub_isAutForm_add
-- name    : GlobalTheory.HCF.FormsSub.isAutForm_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T01:04:11.876851+00:00
-- url     : https://prove2.me/theorems/0fd6363e-c226-5967-a80c-0ef9e5bdde6b
-- title:
--   Forms Sub: is Aut Form add
-- statement:
--   The Forms Sub construction uses the is Aut Form add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraFiniteFormsGLSingleCharSpanMem.lean#L28-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraFiniteFormsGLSingleCharSpanMem.lean#L28-L72

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_e8.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFiniteFormsGLSingleCharSpanMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.HCF GlobalTheory.HCF.FormsSub
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.HCF.FormsSub.isAutForm_add {φ ψ : Sm E a} (hφ : IsAutForm φ) (hψ : IsAutForm ψ) : IsAutForm (φ + ψ) := by sorry
