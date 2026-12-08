-- Prove2me | solution 3 for GroundTheory.Arith.Abelian.MaxIdealPoint.val_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:49:38.298529+00:00
-- url     : https://prove2.me/submissions/fd44a54e-02db-4cf2-b9c8-a3dd77db819c

import Mathlib
import Definitions.hex_a3.hex_10.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupInverse
import Definitions.hex_ed.hex_3b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
variable [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪]
variable {F : FormalGroup 𝒪}
open GroundTheory.Arith.Abelian.MaxIdealPoint
theorem solution (x : MaxIdealPoint F) :
    (-x).val = psEvalAt (GroundTheory.LocalField.FormalGroup.inv F : MvPowerSeries Unit 𝒪) fun _ => x.val := by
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
  | (try unfold MvPowerSeries; try unfold Unit; try unfold x.val; first | rfl | simp_all | ring | omega | grind | aesop)
