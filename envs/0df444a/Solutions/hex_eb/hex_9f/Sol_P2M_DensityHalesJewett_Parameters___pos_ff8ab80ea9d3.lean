-- Prove2me | solution 1 for P2M_DensityHalesJewett_Parameters___pos_ff8ab80ea9d3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:46:35.586478+00:00
-- url     : https://prove2.me/submissions/5ce4c61b-0985-4743-92ca-6986ba411130

module
public import Definitions.hex_b5.hex_da.Def_DensityHalesJewett_UniformFibers
public import Mathlib.Tactic.Linarith
public import Definitions.hex_0c.hex_49.Def_DensityHalesJewett_DensityIncrement_Parameters
public import Theorems.hex_5c.hex_15.Thm_P2M_DensityHalesJewett_Parameters___pos_cbbd8dd6ec1a

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
open DensityHalesJewett.Parameters
namespace DensityHalesJewett.Parameters
theorem _root_.solution {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) : 0 < γ k δ := by
  unfold γ
  positivity [η_pos hk hδ]
end DensityHalesJewett.Parameters
