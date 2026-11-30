-- Prove2me | solution 1 for P2M_DensityHalesJewett_Parameters___lt___div_two_78cb3efbfa1f
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:45:58.501725+00:00
-- url     : https://prove2.me/submissions/79664571-304b-4f5a-a89d-a04bad842ecb

module
public import Definitions.hex_b5.hex_da.Def_DensityHalesJewett_UniformFibers
public import Mathlib.Tactic.Linarith
public import Definitions.hex_0c.hex_49.Def_DensityHalesJewett_DensityIncrement_Parameters
public import Theorems.hex_5a.hex_5d.Thm_P2M_DensityHalesJewett_Parameters___pos_23b606dc2fe4

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
open DensityHalesJewett.Parameters
namespace DensityHalesJewett.Parameters
theorem _root_.solution {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    η k δ < θ k δ / 2 := by
  unfold η
  apply lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
  linarith [θ_pos hk hδ]
end DensityHalesJewett.Parameters
