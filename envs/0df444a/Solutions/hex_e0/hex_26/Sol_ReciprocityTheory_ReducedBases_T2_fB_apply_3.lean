-- Prove2me | solution 3 for ReciprocityTheory.ReducedBases.T2.fB_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:39:10.812378+00:00
-- url     : https://prove2.me/submissions/da7ec50e-0b02-444a-8224-21df0f6912f2

import Definitions.hex_cc.hex_3c.Def_ReciprocityTheory_ReducedBases_GsInnerBOfLt
import Definitions.hex_45.hex_df.Def_ReciprocityTheory_ReducedBases_LatDefs
import Definitions.hex_5a.hex_1b.Def_ReciprocityTheory_ReducedBases_TBInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ReducedBases ReciprocityTheory.ReducedBases.T2
open Finset InnerProductSpace Matrix
variable {d : ℕ}
theorem solution (B : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℤ) :
    fB B x = WithLp.toLp 2 (B *ᵥ toReal x) := by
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
  | (try unfold WithLp.toLp; try unfold toReal; first | rfl | simp_all | ring | omega | grind | aesop)
