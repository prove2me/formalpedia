-- Prove2me | solution 3 for QEC.Coding.BDL26FiniteTannerSquare.finSuccGrid_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:36:00.252966+00:00
-- url     : https://prove2.me/submissions/3e04717e-57de-4a43-9674-9e53767deeb5

import Definitions.hex_b6.hex_7f.Def_QEC_Coding_FiniteAlternatingConstruction_Core
import Definitions.hex_78.hex_a2.Def_QEC_Coding_ChainComplex_Duality
import Definitions.hex_c0.hex_29.Def_QEC_Coding_FiniteAlternatingConstruction_TannerSquare
set_option autoImplicit false
open QEC
open QEC.Coding
open QEC.Coding.BDL26FiniteTannerSquare
open BDL26FiniteAlternatingCore
open Module
attribute [instance] TannerSquareData.xFintype TannerSquareData.qFintype
  TannerSquareData.zFintype TannerSquareData.faceFintype
  TannerSquareData.xDecidableEq TannerSquareData.qDecidableEq
  TannerSquareData.zDecidableEq TannerSquareData.faceDecidableEq
theorem solution {m : Nat} (i : Fin m) :
    (finSuccGrid i).1 = i.1 + 1 := by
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
  | (try unfold finSuccGrid; first | rfl | simp_all | ring | omega | grind | aesop)
