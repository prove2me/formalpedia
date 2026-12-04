-- Prove2me | Theorems.hex_09.hex_c6.Thm_UpperTheory_V_Af_sep_of_conj
-- name    : UpperTheory.V.Af.sep_of_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:04:12.312398+00:00
-- url     : https://prove2.me/theorems/09c6e527-7de6-5883-8fb9-821a2d3706f4
-- title:
--   Af: sep of conj
-- statement:
--   The Af construction uses the sep of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ConjSep.lean#L211-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ConjSep.lean#L211-L213

import Mathlib
import Definitions.hex_33.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HasCohomology
import Definitions.hex_4e.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConjSep
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.LFun
open UpperTheory UpperTheory.V UpperTheory.V.Af
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem UpperTheory.V.Af.sep_of_conj {π π' : CuspSub E a} {τ τ' : SmIrr (GL (Fin a) (Af E))} {σ : ℂ ≃+* ℂ} (h : IsFinComp π τ)
    (h' : IsFinComp π' τ') (hc : IsConjBy σ τ τ') : Sep σ π.finPart π'.finPart ∧ Sep σ.symm π'.finPart π.finPart := by sorry
