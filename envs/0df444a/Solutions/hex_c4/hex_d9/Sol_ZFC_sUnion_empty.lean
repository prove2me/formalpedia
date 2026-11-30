-- Prove2me | solution 1 for ZFC.sUnion_empty
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:45:03.407597+00:00
-- url     : https://prove2.me/submissions/e4555777-3872-4f52-b4a4-fa9320d3f09d

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_d1.hex_c7.Def_ZFC_ops


universe u
namespace ZFC

theorem _root_.solution : ⋃₀ (∅ : ZFC.{u}) = ∅ := by
  exact _root_.ZFSet.sUnion_empty


end ZFC
