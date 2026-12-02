-- Prove2me | solution 1 for Besicovitch.half_lt_sStar_and_sStar_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:03:37.120552+00:00
-- url     : https://prove2.me/submissions/0981a863-78a0-48d6-8947-f167a3ff5dbf

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
public import Theorems.hex_73.hex_04.Thm_Besicovitch_sStar_mem_closedOpen_isolation_box

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution (h : ∃ c B : ℝ, IsEndpointPair c B) :
    1 / 2 < sStar ∧ sStar < 1 := by
  rcases sStar_mem_closedOpen_isolation_box h with ⟨hl, hu⟩
  constructor <;> norm_num at hl hu ⊢ <;> linarith
end Besicovitch
