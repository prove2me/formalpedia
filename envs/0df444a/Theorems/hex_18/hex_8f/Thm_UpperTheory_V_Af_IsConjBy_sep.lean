-- Prove2me | Theorems.hex_18.hex_8f.Thm_UpperTheory_V_Af_IsConjBy_sep
-- name    : UpperTheory.V.Af.IsConjBy.sep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:01:44.606972+00:00
-- url     : https://prove2.me/theorems/188fa1cf-aade-553c-bf1b-9ed02a663df5
-- title:
--   Is Conj By: sep
-- statement:
--   The Is Conj By construction uses the sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ConjSep.lean#L82-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ConjSep.lean#L82-L91

import Mathlib
import Definitions.hex_33.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HasCohomology
import Definitions.hex_4e.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConjSep
import Theorems.hex_28.hex_40.Thm_Formalism_DivisionValues_GluingInclusion_sep
import Theorems.hex_81.hex_93.Thm_GlobalTheory_MemLoc_CrisUnique_sep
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

theorem UpperTheory.V.Af.IsConjBy.sep {E : Type} [Field E] [NumberField E] {a : ℕ} {σ : ℂ ≃+* ℂ} {τ τ' : SmIrr (GL (Fin a) (Af E))}
    (h : IsConjBy σ τ τ') : Sep σ τ.ρ τ'.ρ ∧ Sep σ.symm τ'.ρ τ.ρ := by sorry
