-- Prove2me | Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
-- name    : P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:57:42.58427+00:00
-- url     : https://prove2.me/theorems/39c443d1-14c1-5339-9101-59a95adf3151
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  c3eqv Carry trans 9a77edd08c59: P2 M Formalism Main Notions Bridge Lemma  c3eqv Carry trans 9a77edd08c59
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  c3eqv Carry trans 9a77edd08c59 construction uses the P2 M Formalism Main Notions Bridge Lemma  c3eqv Carry trans 9a77edd08c59 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FibreCountOfIdentification.lean#L42-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FibreCountOfIdentification.lean#L42-L53

import Definitions.hex_90.hex_6d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FibreCountOfPositions
import Mathlib
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_4f.hex_6f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FibreCountOfIdentification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T' : E}
variable {Λ : Submodule (𝓞 E) S.V} {φ ψ : S.V ≃ₗ[E] S.V} {F₁ F₂ F₃ : LFlag S r T'}

theorem P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59 (h : c3eqv_Carry Λ φ F₁ F₂) (h' : c3eqv_Carry Λ ψ F₂ F₃) :
    c3eqv_Carry Λ (φ.trans ψ) F₁ F₃ := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«c3eqv_Carry».«trans» := P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
