-- Prove2me | solution 1 for monotone_path_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:08:28.966845+00:00
-- url     : https://prove2.me/submissions/272b39b3-ea50-45ae-8c1c-88cf44b548e3

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homotopy.Basic
import Definitions.hex_60.hex_38.Def_Lean4_monotone_path
import Theorems.hex_ce.hex_5e.Thm_monotone_path_bounded_left
import Theorems.hex_65.hex_43.Thm_monotone_path_bounded_right

set_option autoImplicit true
open scoped unitInterval
theorem _root_.solution {α : Type*} {x y : α} [TopologicalSpace α] [Preorder α]
  {γ : Path x y} (hγ : Monotone γ) (t : I) : x ≤ γ t ∧ γ t ≤ y :=
  ⟨monotone_path_bounded_left hγ t, monotone_path_bounded_right hγ t⟩
