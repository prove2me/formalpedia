-- Prove2me | Theorems.hex_10.hex_9b.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_isom_symm_edbf60e6a1da
-- name    : P2M_Formalism_MainNotions_BridgeLemma__c3eqv_isom_symm_edbf60e6a1da
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:59:45.645296+00:00
-- url     : https://prove2.me/theorems/109b13af-4f81-566b-b844-1dfb029f51f3
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  c3eqv isom symm edbf60e6a1da: P2 M Formalism Main Notions Bridge Lemma  c3eqv isom symm edbf60e6a1da
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  c3eqv isom symm edbf60e6a1da construction uses the P2 M Formalism Main Notions Bridge Lemma  c3eqv isom symm edbf60e6a1da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FibreCountOfPositions.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FibreCountOfPositions.lean#L50-L56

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

theorem P2M_Formalism_MainNotions_BridgeLemma__c3eqv_isom_symm_edbf60e6a1da {n : S.V ≃ₗ[E] S.V} (h : n ∈ Formalism.HermitianLatticesTheory.isom S.hT) : n.symm ∈ Formalism.HermitianLatticesTheory.isom S.hT := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«c3eqv_isom_symm» := P2M_Formalism_MainNotions_BridgeLemma__c3eqv_isom_symm_edbf60e6a1da
