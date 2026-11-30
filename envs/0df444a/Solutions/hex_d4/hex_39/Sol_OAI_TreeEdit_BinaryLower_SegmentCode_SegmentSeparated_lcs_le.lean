-- Prove2me | solution 1 for OAI.TreeEdit.BinaryLower.SegmentCode.SegmentSeparated.lcs_le
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T18:22:38.586281+00:00
-- url     : https://prove2.me/submissions/2a4916e3-5277-40dd-affa-11dfee5fb1a7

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
import Definitions.hex_73.hex_b2.Def_OAI_Combinatorics_BinaryEdit_FiniteCoordinates
import Definitions.hex_bd.hex_e2.Def_OAI_Combinatorics_BinaryEdit_FiniteWordDetection
import Definitions.hex_99.hex_0f.Def_OAI_Combinatorics_BinaryEdit_CheapTranslations
import Definitions.hex_50.hex_79.Def_OAI_Combinatorics_BinaryEdit_Distortion
import Definitions.hex_5e.hex_5a.Def_OAI_Combinatorics_BinaryEdit_EditMetric
import Definitions.hex_a1.hex_63.Def_OAI_Combinatorics_BinaryEdit_ParameterImage
import Definitions.hex_d4.hex_a1.Def_OAI_Combinatorics_BinaryEdit_FiniteParameters
import Definitions.hex_8a.hex_ca.Def_OAI_Combinatorics_BinaryEdit_EncodedImage
import Definitions.hex_0c.hex_43.Def_OAI_Combinatorics_BinaryEdit_FiniteFamilyTransfer
import Definitions.hex_cf.hex_ab.Def_OAI_Combinatorics_BinaryEdit_CodeNumerics
import Definitions.hex_d3.hex_62.Def_OAI_Combinatorics_BinaryEdit_RandomMatching
import Definitions.hex_f0.hex_d4.Def_OAI_Combinatorics_BinaryEdit_SegmentMatchingCount
import Definitions.hex_98.hex_45.Def_OAI_Combinatorics_BinaryEdit_CodeUnionBound
import Definitions.hex_0b.hex_9b.Def_OAI_Combinatorics_BinaryEdit_SegmentCode

open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower OAI.TreeEdit.BinaryLower.SegmentCode
open RandomMatching
theorem h49_win_len {P : ℕ} (x : Fin P → Bool) (a i : ℕ) (hi : i + a ≤ P) :
    (((List.ofFn x).drop i).take a).length = a := by
  simp; omega

theorem h49_win_get {P : ℕ} (x : Fin P → Bool) (a i : ℕ) (hi : i + a ≤ P) (t : Fin a) (h) :
    (((List.ofFn x).drop i).take a).get ⟨t.val, h⟩ = x (window a i hi t) := by
  simp [window]

theorem solution {K P a₀ : ℕ} {c : Fin K → Fin P → Bool}
    (hc : SegmentSeparated c a₀) (k l : Fin K) (hkl : k ≠ l)
    (a i j : ℕ) (ha : a₀ ≤ a) (hi : i+a ≤ P) (hj : j+a ≤ P) :
    100 * lcs (((List.ofFn (c k)).drop i).take a)
      (((List.ofFn (c l)).drop j).take a) ≤ 99*a := by
  obtain ⟨z, hzx, hzy, hzl⟩ := exists_lcs (((List.ofFn (c k)).drop i).take a)
      (((List.ofFn (c l)).drop j).take a)
  rw [← hzl]
  obtain ⟨F, hF⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hzx
  obtain ⟨G, hG⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hzy
  have lx := h49_win_len (c k) a i hi
  have ly := h49_win_len (c l) a j hj
  let f : IncreasingPositions a z.length :=
    ⟨fun t => ⟨(F t).val, by have := (F t).isLt; omega⟩, fun s t h => by
      have := F.strictMono h; exact this⟩
  let g : IncreasingPositions a z.length :=
    ⟨fun t => ⟨(G t).val, by have := (G t).isLt; omega⟩, fun s t h => by
      have := G.strictMono h; exact this⟩
  apply hc k l hkl a i j ha hi hj z.length f g
  intro t
  have e1 := hF t
  have e2 := hG t
  rw [← h49_win_get (c k) a i hi (f.1 t) (F t).isLt, ← h49_win_get (c l) a j hj (g.1 t) (G t).isLt]
  exact e1.symm.trans e2

