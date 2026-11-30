-- Prove2me | solution 1 for GlobalTheory.GamMul.Cong.isOpen_congK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:06:42.960128+00:00
-- url     : https://prove2.me/submissions/b3fe2fc4-3abe-4fd8-a7b0-a87f37f32a0e

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_dd.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixIntegralIntegrableLinear
import Definitions.hex_62.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmallOpenCompactNormal
import Theorems.hex_d4.hex_cc.Thm_GlobalTheory_GamMul_box_eq_standard_box
import Theorems.hex_26.hex_a7.Thm_GlobalTheory_LocMod_Inhab_isOpen_box


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
noncomputable section
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.Cong
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.GamMul.Cong
theorem _root_.solution (m : ℕ) (c : kˣ) : IsOpen (congK m c : Set (GL (Fin m) k)) := by
  have hb : IsOpen (box m m c) := by rw [box_eq_standard_box]; exact GlobalTheory.LocMod.Inhab.isOpen_box c
  exact GlobalTheory.SplitFlip.isOpen_KO.inter
    (hb.preimage (f := fun g : GL (Fin m) k => g.val - 1) (Units.continuous_val.sub continuous_const))
end GlobalTheory.GamMul.Cong
