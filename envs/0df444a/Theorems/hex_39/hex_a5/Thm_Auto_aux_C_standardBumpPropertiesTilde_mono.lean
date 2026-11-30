-- Prove2me | Theorems.hex_39.hex_a5.Thm_Auto_aux_C_standardBumpPropertiesTilde_mono
-- name    : Auto.aux_C_standardBumpPropertiesTilde_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:55:16.856052+00:00
-- url     : https://prove2.me/theorems/39a5e5fa-0774-5cb9-ac10-23ad55154521
-- title:
--   Auto: aux C standard Bump Properties Tilde mono
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierDerivativeEstimate`, this makes the explicit Fourier-side
--   constant available uniformly for every derivative order at most the stated order.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4562-L4568
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4562-L4568

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_C_standardBumpPropertiesTilde_mono (m k N : ℕ) (hk : k ≤ N) :
    C_standardBumpPropertiesTilde m k ≤ C_standardBumpPropertiesTilde m N := by sorry
