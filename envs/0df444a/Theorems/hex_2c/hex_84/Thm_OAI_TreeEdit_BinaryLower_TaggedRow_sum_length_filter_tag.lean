-- Prove2me | Theorems.hex_2c.hex_84.Thm_OAI_TreeEdit_BinaryLower_TaggedRow_sum_length_filter_tag
-- name    : OAI.TreeEdit.BinaryLower.TaggedRow.sum_length_filter_tag
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T16:22:55.003996+00:00
-- url     : https://prove2.me/theorems/2c84fd62-15c5-47ea-81da-92328cd8cf03
-- title:
--   Filtering a list by tags partitions its length
-- statement:
--   Let $I$ be a finite set, $\mathrm{tag}:\alpha\to I$, and $z$ a list over $\alpha$. Then
--   $$
--   \sum_{i\in I}\bigl|\{\text{letters of }z\text{ with tag }i\}\bigr|=|z| ,
--   $$
--   where each term is the length of the sublist of letters with tag $i$.
--
--   Every letter is counted once, under its own tag.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/BinaryEdit/TaggedRowLCS.lean#L56-L70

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

open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower OAI.TreeEdit.BinaryLower.TaggedRow
open scoped BigOperators

theorem OAI.TreeEdit.BinaryLower.TaggedRow.sum_length_filter_tag {α I : Type*} [Fintype I] [DecidableEq I]
    (tag : α → I) (z : List α) :
    (∑ i, (z.filter (fun a => decide (tag a = i))).length) = z.length := by sorry
