-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_global_dictionary_prefix_semantics
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T07:12:22.373775+00:00
-- url     : https://prove2.me/submissions/352ac11f-c9c3-4d74-9996-8bbf19e9d04f

import Definitions.hex_cb.hex_b7.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryPrefixSemantics

open DynApproxIdx.Main
open NativeGoodGlobalDictionaryPrefixSemantics NumericParsePass NativePatchEmission NativeRunBoundaries

private theorem preserveLookup {L L' : List ParseSymbol} (hpre : L <+: L')
    {i : ℕ} {a : ParseSymbol} (known : L[i]? = some a) : L'[i]? = some a := by
  obtain ⟨suffix, rfl⟩ := hpre
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp known).1, known]

private theorem preserveEdgeMatches {L L' : List ParseSymbol} (hpre : L <+: L')
    (edge : Edge) (row : Option FragmentRow) (h : edgeMatches L edge row) :
    edgeMatches L' edge row := by
  cases edge with
  | none => cases row <;> simp [edgeMatches] at h ⊢
  | some entry =>
      cases row with
      | none => simp [edgeMatches] at h
      | some r =>
          rcases h with ⟨hname, hcount⟩
          exact ⟨preserveLookup hpre hname, hcount⟩

theorem solution : NativeGoodGlobalDictionaryPrefixSemantics.Spec := by
  intro L L' ids text lower upper left right hprefix hspells hleft hright
  constructor
  · apply hspells.imp
    intro i a hknown
    exact preserveLookup hprefix hknown
  · exact ⟨preserveEdgeMatches hprefix lower left hleft,
      preserveEdgeMatches hprefix upper right hright⟩
