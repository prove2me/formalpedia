-- Prove2me | Theorems.hex_36.hex_b4.Thm_Auto_aux_integrable_scaledBracketBumpReal_translate
-- name    : Auto.aux_integrable_scaledBracketBumpReal_translate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:56:16.870711+00:00
-- url     : https://prove2.me/theorems/36b427c9-a525-4ea9-a701-950d314b34a7
-- title:
--   Auto: aux integrable scaled Bracket Bump Real translate
-- statement:
--   For source label `Auto.twoBumpEstimate` and public theorem
--    `twoBumpEstimate`, this
--   transports scaled-bracket integrability to a translated reflection.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6779-L6782
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6779-L6782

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

theorem Auto.aux_integrable_scaledBracketBumpReal_translate (n s a : ℝ)
    (hn : 1 < n) (hs : 0 < s) :
    Integrable (fun x : ℝ => scaledBracketBumpReal n s (a - x)) := by sorry
