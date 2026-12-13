-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_level_canonical_vocabulary_snapshots_init
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T13:07:06.793954+00:00
-- url     : https://prove2.me/submissions/07a6bb29-3544-4d80-94fd-fa1df64878c7

import Definitions.hex_ac.hex_58.Def_DynApproxIdx_Main_NativeParseLevelCanonicalVocabularySnapshots

open DynApproxIdx.Main.NativeParseLevelCanonicalVocabularySnapshots
open DynApproxIdx.Main.NativeFaithfulExtend
open DynApproxIdx.Main.OrderedNameTable

theorem solution (H : ℕ) :
    Holds H (fun _ => none) (fun _ => [])
      (fun _ q => vocDec [] q) (fun _ x => vocName [] x) [] := by
  intro j hj
  constructor
  · simp [DynApproxIdx.Main.NumericParsePass.models,
      DynApproxIdx.Main.OrderedNameTable.valid,
      DynApproxIdx.Main.OrderedNameTable.sorted,
      DynApproxIdx.Main.OrderedNameTable.Names,
      DynApproxIdx.Main.OrderedNameTable.count,
      DynApproxIdx.Main.MeasuredSequence.Sound,
      DynApproxIdx.Main.MeasuredSequence.flatten]
  · constructor
    · exact ⟨[], by simp⟩
    · constructor <;> rfl
