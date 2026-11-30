-- Prove2me | Theorems.hex_17.hex_a7.Thm_Auto_aux_memW0_convolutionAlong
-- name    : Auto.aux_memW0_convolutionAlong
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:57:16.082341+00:00
-- url     : https://prove2.me/theorems/17a7ab22-7852-5a14-a050-06c6d8d70fe5
-- title:
--   Auto: aux mem W0 convolution Along
-- statement:
--   Auxiliary `W₀` closure for convolution along a vector.  It is used below for
--   the manuscript's convolution direction $e_i^0+e_i^1$.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L671-L685
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L671-L685

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_memW0_convolutionAlong {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperSpace E] [MeasureSpace E]
    [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    (rho : E → ℝ) (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (alpha : E) :
    MemW0 (fun x : E => ∫ q : ℝ, rho (x - q • alpha) * phi q) := by sorry
