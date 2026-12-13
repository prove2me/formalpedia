-- Prove2me | solution 2 for QEC.Coding.BDL26FiniteAlternatingCore.finiteRz_target_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:10.194431+00:00
-- url     : https://prove2.me/submissions/33c14659-d260-40a1-86a3-5117a44572ac

import Definitions.hex_e4.hex_b5.Def_QEC_Coding_FourDimensionalToricCode_Decoder_Multiscale
import Mathlib.LinearAlgebra.StdBasis
import Definitions.hex_b6.hex_7f.Def_QEC_Coding_FiniteAlternatingConstruction_Core
set_option autoImplicit false
open QEC
open QEC.Coding
open QEC.Coding.BDL26FiniteAlternatingCore
open MultiscaleDecoder
open Module
attribute [instance] FiniteCochainCarrier.fintypeC0
attribute [instance] FiniteCochainCarrier.fintypeC1
attribute [instance] FiniteCochainCarrier.fintypeC2
theorem solution (depth i : Nat) (h : 2 * i + 1 < depth) :
    (finiteRzStepIndex depth i h).succ.val = 2 * i + 2 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold finiteRzStepIndex; try unfold depth; try unfold succ.val; first | rfl | simp_all | ring | omega | grind | aesop)
