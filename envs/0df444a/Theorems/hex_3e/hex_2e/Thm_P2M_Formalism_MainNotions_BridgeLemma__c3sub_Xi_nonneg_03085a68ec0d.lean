-- Prove2me | Theorems.hex_3e.hex_2e.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3sub_Xi_nonneg_03085a68ec0d
-- name    : P2M_Formalism_MainNotions_BridgeLemma__c3sub_Xi_nonneg_03085a68ec0d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:58:30.555512+00:00
-- url     : https://prove2.me/theorems/3e2eb8c1-e586-5985-9ef8-806bec9895f6
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  c3sub Xi nonneg 03085a68ec0d: P2 M Formalism Main Notions Bridge Lemma  c3sub Xi nonneg 03085a68ec0d
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  c3sub Xi nonneg 03085a68ec0d construction uses the P2 M Formalism Main Notions Bridge Lemma  c3sub Xi nonneg 03085a68ec0d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenusMassPosOfMassLowerBound.lean#L336-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenusMassPosOfMassLowerBound.lean#L336-L351

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
import Definitions.hex_3a.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenusMassPosOfMassLowerBound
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
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word)

theorem P2M_Formalism_MainNotions_BridgeLemma__c3sub_Xi_nonneg_03085a68ec0d (HH A1 : ℝ) (hA : 0 ≤ A1) (hH : 0 ≤ HH) (s : ℕ) : 0 ≤ XiS D u HH A1 s := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«c3sub_Xi_nonneg» := P2M_Formalism_MainNotions_BridgeLemma__c3sub_Xi_nonneg_03085a68ec0d
