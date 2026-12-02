-- Prove2me | solution 1 for Besicovitch.sStar_mem_isolation_box_of_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:03:39.09892+00:00
-- url     : https://prove2.me/submissions/f4d4731e-8a06-42f6-ab51-d20062ae4794

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
public import Theorems.hex_d3.hex_2f.Thm_Besicovitch_IsEndpointPair_c_mem_isolation_box
public import Theorems.hex_57.hex_c0.Thm_Besicovitch_sStar_eq_of_isEndpointPair_of_unique

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution {c B : ℝ} (h : IsEndpointPair c B)
    (h_unique : ∀ ⦃c' B' : ℝ⦄, IsEndpointPair c' B' → c' = c) :
    6933064218259048 / 10 ^ 16 < sStar ∧
      sStar < 6933064218259050 / 10 ^ 16 := by
  rw [sStar_eq_of_isEndpointPair_of_unique h h_unique]
  constructor
  · have hc := h.c_mem_isolation_box.1
    norm_num at hc ⊢
    linarith
  · have hc := h.c_mem_isolation_box.2
    norm_num at hc ⊢
    linarith
end Besicovitch
