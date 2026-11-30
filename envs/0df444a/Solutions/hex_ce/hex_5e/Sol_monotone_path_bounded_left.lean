-- Prove2me | solution 1 for monotone_path_bounded_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:08:00.216963+00:00
-- url     : https://prove2.me/submissions/61d8bd22-f06b-4285-a24c-d122733f69ea

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homotopy.Basic
import Definitions.hex_60.hex_38.Def_Lean4_monotone_path

set_option autoImplicit true
open scoped unitInterval
theorem _root_.solution {α : Type*} {x y : α} [TopologicalSpace α] [Preorder α]
  {γ : Path x y} (hγ : Monotone γ) (t : I) : x ≤ γ t :=
    Eq.trans_le (id γ.source.symm) (hγ unitInterval.nonneg')
