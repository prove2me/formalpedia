-- Prove2me | Theorems.hex_17.hex_47.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_N_orth_704edeca7edc
-- name    : P2M_Formalism_MainNotions_BridgeLemma__c3eqv_N_orth_704edeca7edc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:59:46.256576+00:00
-- url     : https://prove2.me/theorems/17476e94-8838-584c-809d-311d396c78a3
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  c3eqv N orth 704edeca7edc: P2 M Formalism Main Notions Bridge Lemma  c3eqv N orth 704edeca7edc
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  c3eqv N orth 704edeca7edc construction uses the P2 M Formalism Main Notions Bridge Lemma  c3eqv N orth 704edeca7edc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FibreCountOfPositions.lean#L114-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FibreCountOfPositions.lean#L114-L120

import Definitions.hex_27.hex_df.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PairsModuloNormFixedQuadruple
import Definitions.hex_90.hex_6d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FibreCountOfPositions
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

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

theorem P2M_Formalism_MainNotions_BridgeLemma__c3eqv_N_orth_704edeca7edc {n : S.V ≃ₗ[E] S.V} (hn : n ∈ NLam Λ F) : ∀ x ∈ orth S (Xsp F), n x ∈ orth S (Xsp F) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«c3eqv_N_orth» := P2M_Formalism_MainNotions_BridgeLemma__c3eqv_N_orth_704edeca7edc
