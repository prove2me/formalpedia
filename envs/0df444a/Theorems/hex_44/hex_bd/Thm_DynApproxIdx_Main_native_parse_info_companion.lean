-- Prove2me | Theorems.hex_44.hex_bd.Thm_DynApproxIdx_Main_native_parse_info_companion
-- name    : DynApproxIdx.Main.native_parse_info_companion
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:22:15.908152+00:00
-- url     : https://prove2.me/theorems/44bd1942-4652-563d-ae66-5aa4c54a4455
-- title:
--   Compact persistent parse endpoint summaries are exact and cost at most 32 bounded native operations
-- statement:
--   The leaf and two-child callbacks compute the raw volume, token and parent counts, both canonical endpoint IDs, leading and trailing arities, and partition bits. For a leaf the input is its numeric ID, arity, child spelling width and side bit. For a parent the two previously installed compact child records suffice. Each callback uses at most 32 native operations and touches only nine scratch registers and nine output fields. Its result represents exactly the abstract endpoint summary of the concatenated token sequence.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, maintaining the parent count, raw coordinates and run endpoints of persistent parse fragments.

import Definitions.hex_c3.hex_06.Def_DynApproxIdx_Main_NativeParseInfo

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseInfo

theorem native_parse_info_companion : NativeParseInfoSpec ∧
    (∀ (op : FragmentPass) (name : ParseSymbol→ℕ) (x : ParseSymbol),
      leaf (name x) x.spell.length (flag op x)=encode op name (MeasuredParseEndpoints.info op [x])) ∧
    ∀ (op : FragmentPass) (name : ParseSymbol→ℕ) (a b : List ParseSymbol),
      a≠[] → b≠[] → (∀u∈a++b,∀v∈a++b,name u=name v → u=v) →
      combine (kind op) (encode op name (MeasuredParseEndpoints.info op a)) (encode op name (MeasuredParseEndpoints.info op b))=
        encode op name (MeasuredParseEndpoints.info op (a++b)) := by sorry
end DynApproxIdx.Main
