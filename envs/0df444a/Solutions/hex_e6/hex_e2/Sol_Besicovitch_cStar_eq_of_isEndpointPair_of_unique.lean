-- Prove2me | solution 1 for Besicovitch.cStar_eq_of_isEndpointPair_of_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:58:17.149563+00:00
-- url     : https://prove2.me/submissions/c709e401-5cd0-4b3e-99c0-0ec706bc3582

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
public import Theorems.hex_1e.hex_b8.Thm_Besicovitch_endpoint_first_coordinates_bddBelow

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution {c B : ℝ} (h : IsEndpointPair c B)
    (h_unique : ∀ ⦃c' B' : ℝ⦄, IsEndpointPair c' B' → c' = c) : cStar = c := by
  apply le_antisymm
  · exact csInf_le endpoint_first_coordinates_bddBelow ⟨B, h⟩
  · rw [cStar]
    apply le_csInf
    · exact ⟨c, B, h⟩
    · rintro c' ⟨B', h'⟩
      exact (h_unique h').ge
end Besicovitch
