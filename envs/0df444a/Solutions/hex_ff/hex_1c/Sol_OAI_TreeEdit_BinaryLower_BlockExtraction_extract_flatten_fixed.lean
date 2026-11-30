-- Prove2me | solution 1 for OAI.TreeEdit.BinaryLower.BlockExtraction.extract_flatten_fixed
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T18:52:08.523511+00:00
-- url     : https://prove2.me/submissions/9dd4fcc5-be5c-4f16-b1cf-d02828f7e073

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/BinaryEdit/BlockExtraction.lean:L22-L41
-- (upload_full_project.md Phase 4): solution for node OAI.TreeEdit.BinaryLower.BlockExtraction.extract_flatten_fixed. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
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

-- ---- from OAI.Combinatorics.BinaryEdit.BlockExtraction ----
namespace OAI

/-! Exact contiguous-window extraction from fixed-width block concatenations. -/

namespace TreeEdit.BinaryLower
namespace BlockExtraction

/-- The i-th fixed-width block is exactly the corresponding window of the
flattened list. This includes width zero. -/
theorem extract_flatten_fixed {α : Type*} (blocks : List (List α)) (B : ℕ)
    (hB : ∀ z ∈ blocks, z.length = B) (i : ℕ) (hi : i < blocks.length) :
    (blocks.flatten.drop (i * B)).take B = blocks[i] := by
  induction blocks generalizing i with
  | nil => simp at hi
  | cons z zs ih =>
      have hz : z.length = B := hB z (by simp)
      have hzs : ∀ t ∈ zs, t.length = B := fun t ht => hB t (by simp [ht])
      cases i with
      | zero =>
          simp only [Nat.zero_mul, List.drop_zero, List.flatten_cons, List.getElem_cons_zero]
          rw [← hz, List.take_left]
      | succ i =>
          have hi' : i < zs.length := by simpa using hi
          have hmul : (i + 1) * B = z.length + i * B := by rw [hz]; ring
          simp only [List.flatten_cons, List.getElem_cons_succ]
          rw [hmul, List.drop_length_add_append]
          exact ih hzs i hi'

end BlockExtraction
end TreeEdit.BinaryLower

end OAI

-- ---- platform node ----
open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower OAI.TreeEdit.BinaryLower.BlockExtraction


theorem solution : type_of% @_root_.OAI.TreeEdit.BinaryLower.BlockExtraction.extract_flatten_fixed := @_root_.OAI.TreeEdit.BinaryLower.BlockExtraction.extract_flatten_fixed
