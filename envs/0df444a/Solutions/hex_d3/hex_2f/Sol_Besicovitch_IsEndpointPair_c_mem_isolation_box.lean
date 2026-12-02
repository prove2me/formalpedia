-- Prove2me | solution 1 for Besicovitch.IsEndpointPair.c_mem_isolation_box
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:55:52.93008+00:00
-- url     : https://prove2.me/submissions/a980de11-4d9c-4a93-b4b7-255144446a86

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
namespace IsEndpointPair
theorem _root_.solution {c B : ℝ} (h : IsEndpointPair c B) :
    13866128436518096 / 10 ^ 16 < c ∧ c < 13866128436518100 / 10 ^ 16 := by
  exact ⟨h.1, h.2.1⟩
end IsEndpointPair
end Besicovitch
