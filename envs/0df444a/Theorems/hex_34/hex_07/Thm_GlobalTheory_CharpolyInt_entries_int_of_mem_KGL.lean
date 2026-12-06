-- Prove2me | Theorems.hex_34.hex_07.Thm_GlobalTheory_CharpolyInt_entries_int_of_mem_KGL
-- name    : GlobalTheory.CharpolyInt.entries_int_of_mem_KGL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T18:53:07.272684+00:00
-- url     : https://prove2.me/theorems/340705ca-6b71-5aa8-b8d6-1c4e611e9db3
-- title:
--   Charpoly Int: entries int of mem KGL
-- statement:
--   The Charpoly Int construction uses the entries int of mem KGL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyIntegralUnitConstCoeffOfMemMaxCompact.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyIntegralUnitConstCoeffOfMemMaxCompact.lean#L21-L32

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_c8.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyIntegralUnitConstCoeffOfMemMaxCompact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CharpolyInt

theorem GlobalTheory.CharpolyInt.entries_int_of_mem_KGL {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (n : ℕ)
    (g : GL (Fin n) (w.adicCompletion E)) (hg : g ∈ GlobalTheory.LFun.KGL w n) :
    (∀ i j, g.1 i j ∈ w.adicCompletionIntegers E) ∧ ∀ i j, (g⁻¹).1 i j ∈ w.adicCompletionIntegers E := by sorry
