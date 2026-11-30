-- Prove2me | Theorems.hex_3d.hex_56.Thm_OAI_TreeEdit_BinaryLower_CutAggregation_cut_mass_bound
-- name    : OAI.TreeEdit.BinaryLower.CutAggregation.cut_mass_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T16:44:02.230406+00:00
-- url     : https://prove2.me/theorems/3d5675f9-4884-493e-b3a5-609bec696466
-- title:
--   Total cut weight is bounded by total distance
-- statement:
--   Let $S$ be finite, $F:S\to\ell_1$, and $\|F(x)-F(y)\|_1=\sum_cA_c|U_c(x)-U_c(y)|$ with $A_c\ge0$. Suppose every $c$ with $A_c\ne0$ separates some pair, $|U_c(x)-U_c(y)|=1$. Then
--   $$
--   \sum_cA_c\le\frac12\sum_{(x,y)\in S\times S}\|F(x)-F(y)\|_1 .
--   $$
--
--   Each cut in use separates at least one ordered pair in each direction.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/BinaryEdit/CutAggregation.lean#L75-L115

import Mathlib
import Definitions.hex_ef.hex_07.Def_BinaryEditLower
import Definitions.hex_50.hex_ad.Def_OAI_Combinatorics_TreeEdit_Model__BinaryEditLower
import Definitions.hex_49.hex_05.Def_OAI_Combinatorics_BinaryEdit_Model
import Definitions.hex_d7.hex_55.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeWords
import Definitions.hex_8b.hex_a4.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeGeometry
import Definitions.hex_ec.hex_e8.Def_OAI_Combinatorics_BinaryEdit_FiniteVectors
import Definitions.hex_a1.hex_d9.Def_OAI_Combinatorics_BinaryEdit_FiniteVectorRestrictions
import Definitions.hex_f5.hex_fe.Def_OAI_Combinatorics_BinaryEdit_WordFinite
import Definitions.hex_78.hex_e7.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeInstantiation
import Definitions.hex_93.hex_15.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeTags
import Definitions.hex_46.hex_87.Def_OAI_Combinatorics_BinaryEdit_TaggedGaps
import Definitions.hex_3d.hex_90.Def_OAI_Combinatorics_BinaryEdit_TaggedNonsplit
import Definitions.hex_1f.hex_7f.Def_OAI_Combinatorics_TreeEdit_EditMetric__BinaryEditLower
import Definitions.hex_3f.hex_08.Def_OAI_Combinatorics_TreeEdit_Alignments__BinaryEditLower
import Definitions.hex_45.hex_6d.Def_OAI_Combinatorics_BinaryEdit_LCS
import Definitions.hex_72.hex_6c.Def_OAI_Combinatorics_BinaryEdit_TaggedExtraction
import Definitions.hex_b4.hex_5f.Def_OAI_Combinatorics_BinaryEdit_BlockExtraction
import Definitions.hex_40.hex_0f.Def_OAI_Combinatorics_BinaryEdit_TaggedRowLCS
import Definitions.hex_83.hex_7a.Def_OAI_Combinatorics_BinaryEdit_FiniteSeparation
import Definitions.hex_a2.hex_d7.Def_OAI_Combinatorics_BinaryEdit_Branching
import Definitions.hex_86.hex_e0.Def_OAI_Combinatorics_BinaryEdit_FiniteActivityBridge
import Definitions.hex_a7.hex_fc.Def_OAI_Combinatorics_BinaryEdit_FiniteFourier
import Definitions.hex_b8.hex_ac.Def_OAI_Combinatorics_BinaryEdit_ScalarCutsBool

open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower
universe u v

theorem OAI.TreeEdit.BinaryLower.CutAggregation.cut_mass_bound {S : Type u} {C : Type v} [Fintype S] [Fintype C]
    (F : S → TreeEdit.RealL1) (U : C → S → ℝ) (A : C → ℝ)
    (hA : ∀ c, 0 ≤ A c)
    (hcut : ∀ c, A c = 0 ∨ ∃ x y, |U c x - U c y| = 1)
    (hrep : ∀ x y, ‖F x - F y‖ = ∑ c, A c * |U c x - U c y|) :
    ∑ c, A c ≤ (∑ p : S × S, ‖F p.1 - F p.2‖) / 2 := by sorry
