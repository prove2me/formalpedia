-- Prove2me | solution 2 for OAI.TreeEdit.BinaryLower.FiniteAlphabet.tagged_alphabet_card_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T20:12:16.225816+00:00
-- url     : https://prove2.me/submissions/e9b66fe4-bf9c-4ffb-9ef6-80eddb22efd7

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/BinaryEdit/FiniteAlphabet.lean:L58-L78
-- (upload_full_project.md Phase 4): solution for node OAI.TreeEdit.BinaryLower.FiniteAlphabet.tagged_alphabet_card_le. The node keeps its source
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

-- ---- from OAI.Combinatorics.BinaryEdit.FiniteAlphabet ----
namespace OAI

namespace TreeEdit.BinaryLower.FiniteAlphabet

open scoped BigOperators

/-- Bound the tagged residue alphabet on literal fixed-length leaf words.
The local Fintype instances are constructed here, rather than presupposed. -/
theorem tagged_alphabet_card_le {m k H : ℕ}
    (Q : Word (Fin m) k → ℕ)
    (hQpos : ∀ a, 0 < Q a) (hQupper : ∀ a, Q a ≤ H) :
    Nat.card (Σ a : Word (Fin m) k, ZMod (Q a)) ≤ m ^ k * H := by
  classical
  let : Fintype (Word (Fin m) k) :=
    Fintype.ofEquiv (Fin k → Fin m) (Equiv.vectorEquivFin (Fin m) k).symm
  let (a : Word (Fin m) k) : NeZero (Q a) := ⟨Nat.ne_of_gt (hQpos a)⟩
  have hleaf : Fintype.card (Word (Fin m) k) = m ^ k := by
    let e : Word (Fin m) k ≃ (Fin k → Fin m) := Equiv.vectorEquivFin (Fin m) k
    calc
      Fintype.card (Word (Fin m) k) = Fintype.card (Fin k → Fin m) := Fintype.card_congr e
      _ = m ^ k := by simp
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [ZMod.card]
  calc
    (∑ a, Q a) ≤ ∑ _a : Word (Fin m) k, H :=
      Finset.sum_le_sum fun a _ => hQupper a
    _ = m ^ k * H := by simp [hleaf]

end TreeEdit.BinaryLower.FiniteAlphabet

end OAI

-- ---- platform node ----
open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower OAI.TreeEdit.BinaryLower.FiniteAlphabet
open scoped BigOperators


theorem solution : type_of% @_root_.OAI.TreeEdit.BinaryLower.FiniteAlphabet.tagged_alphabet_card_le := @_root_.OAI.TreeEdit.BinaryLower.FiniteAlphabet.tagged_alphabet_card_le
