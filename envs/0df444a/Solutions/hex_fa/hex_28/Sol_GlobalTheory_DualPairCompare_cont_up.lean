-- Prove2me | solution 1 for GlobalTheory.DualPairCompare.cont_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:01:31.975053+00:00
-- url     : https://prove2.me/submissions/4d0a11b8-4e82-4357-88f0-5f0b2fdb33b1

import Mathlib
import Definitions.hex_5c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_StdCharIffInt
import Definitions.hex_4e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CoordDnApply
import Theorems.hex_ee.hex_08.Thm_GlobalTheory_DualPairCompare_gen_cont


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.DualPairCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke
namespace GlobalTheory.DualPairCompare
theorem _root_.solution (A B : HSp D) : Continuous (coordUp A B) ∧ Continuous (coordUp A B).symm :=
  gen_cont _ _ (gramInv_mul A)
end GlobalTheory.DualPairCompare
