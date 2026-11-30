-- Prove2me | Theorems.hex_06.hex_58.Thm_P2M_Formalism_MainNotions_BridgeLemma__class_count_fibres_93c1e6f5181a
-- name    : P2M_Formalism_MainNotions_BridgeLemma__class_count_fibres_93c1e6f5181a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:58:44.389413+00:00
-- url     : https://prove2.me/theorems/0658dcca-70e6-5e71-bb6c-95d8d02b82a6
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  class count fibres 93c1e6f5181a: P2 M Formalism Main Notions Bridge Lemma  class count fibres 93c1e6f5181a
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  class count fibres 93c1e6f5181a construction uses the P2 M Formalism Main Notions Bridge Lemma  class count fibres 93c1e6f5181a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericCountAllConstants.lean#L141-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericCountAllConstants.lean#L141-L218

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_MainNotions_BridgeLemma__class_count_fibres_93c1e6f5181a {α β : Type} (X : Set α) (R : α → α → Prop) (hR : Equivalence R) (φ : α → β) (B : Set β)
    (hφ : ∀ a ∈ X, φ a ∈ B) (K : ℝ≥0∞) (hK : ∀ y ∈ B, (cntCl {a | a ∈ X ∧ φ a = y} R : ℝ≥0∞) ≤ K) :
    (cntCl X R : ℝ≥0∞) ≤ (B.encard : ℝ≥0∞) * K := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«class_count_fibres» := P2M_Formalism_MainNotions_BridgeLemma__class_count_fibres_93c1e6f5181a
