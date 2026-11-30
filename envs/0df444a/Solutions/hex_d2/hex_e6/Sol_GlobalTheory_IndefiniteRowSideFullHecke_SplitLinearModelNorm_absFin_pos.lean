-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm.absFin_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:01:30.415336+00:00
-- url     : https://prove2.me/submissions/d48b173a-9c73-4c45-ad4d-f7b755e1b1f2

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Theorems.hex_bb.hex_d3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitLinearModelNorm_absV_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm
theorem _root_.solution (D : D7) (x : (AE D)ˣ) : 0 < absFin D x :=
  finprod_induction (fun r : ℝ => 0 < r) one_pos (fun _ _ => mul_pos) fun v => absV_pos _ v _
end GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm
