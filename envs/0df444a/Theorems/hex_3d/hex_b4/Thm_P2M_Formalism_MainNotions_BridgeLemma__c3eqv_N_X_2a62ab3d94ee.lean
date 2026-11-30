-- Prove2me | Theorems.hex_3d.hex_b4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_N_X_2a62ab3d94ee
-- name    : P2M_Formalism_MainNotions_BridgeLemma__c3eqv_N_X_2a62ab3d94ee
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:59:42.584185+00:00
-- url     : https://prove2.me/theorems/3db47e42-768c-570e-91e8-253e16cb5be0
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  c3eqv N X 2a62ab3d94ee: P2 M Formalism Main Notions Bridge Lemma  c3eqv N X 2a62ab3d94ee
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  c3eqv N X 2a62ab3d94ee construction uses the P2 M Formalism Main Notions Bridge Lemma  c3eqv N X 2a62ab3d94ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FibreCountOfPositions.lean#L110-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FibreCountOfPositions.lean#L110-L112

import Definitions.hex_27.hex_df.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PairsModuloNormFixedQuadruple
import Definitions.hex_90.hex_6d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FibreCountOfPositions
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ}
variable {T : E} (F : LFlag S r T)
variable {F} {Λ : Submodule (𝓞 E) S.V}

theorem P2M_Formalism_MainNotions_BridgeLemma__c3eqv_N_X_2a62ab3d94ee {n : S.V ≃ₗ[E] S.V} (hn : n ∈ NLam Λ F) : ∀ x ∈ Xsp F, n x ∈ Xsp F := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«c3eqv_N_X» := P2M_Formalism_MainNotions_BridgeLemma__c3eqv_N_X_2a62ab3d94ee
