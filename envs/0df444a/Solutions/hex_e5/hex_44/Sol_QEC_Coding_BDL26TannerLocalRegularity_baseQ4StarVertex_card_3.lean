-- Prove2me | solution 3 for QEC.Coding.BDL26TannerLocalRegularity.baseQ4StarVertex_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:46:37.719215+00:00
-- url     : https://prove2.me/submissions/e294e0c3-ca44-48b8-bc6a-b1f76af0dcd8

import Definitions.hex_c0.hex_29.Def_QEC_Coding_FiniteAlternatingConstruction_TannerSquare
import Definitions.hex_a5.hex_55.Def_QEC_Coding_FiniteAlternatingConstruction_LocalRegularity
set_option autoImplicit false
open QEC
open QEC.Coding
open QEC.Coding.BDL26TannerLocalRegularity
open Module
open BDL26FiniteAlternatingCore
open BDL26FiniteTannerSquare
universe u
theorem solution :
    Fintype.card (QStarVertex baseTannerSquarePresentation (4 : BaseQubit)) = 3 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold BaseQubit; first | rfl | omega | ring | norm_num | simp_all | grind)
