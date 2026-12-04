-- Prove2me | solution 1 for GlobalTheory.HeightCounting.RowWD.special_not_mono0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:20:13.614704+00:00
-- url     : https://prove2.me/submissions/c99731d4-7bc2-4821-8feb-56ec6883c8cf

import Mathlib
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_b2.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpecialNotMono0
import Theorems.hex_92.hex_c3.Thm_GlobalTheory_HeightCounting_not_mono0_lpSp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting
open Formalism.BasicNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.L2.Host GlobalTheory.WeilDeligne
namespace GlobalTheory.HeightCounting
namespace RowWD
theorem _root_.solution (D : D7) (σ w) : ¬ ((RowWD.special D).par σ w).mono0 :=
  not_mono0_lpSp _ (by have := D.R.two_le_m; have := D.R.m_add_three_le_k; unfold Ranks.r; omega)
end RowWD
end GlobalTheory.HeightCounting
