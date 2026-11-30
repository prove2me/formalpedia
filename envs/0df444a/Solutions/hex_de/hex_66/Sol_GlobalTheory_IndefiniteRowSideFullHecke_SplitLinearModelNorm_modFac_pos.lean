-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm.modFac_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:10:39.635065+00:00
-- url     : https://prove2.me/submissions/2309c6be-1d0d-4e15-975e-631b7ff636fe

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Theorems.hex_d2.hex_e6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitLinearModelNorm_absFin_pos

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
variable {D : D7}
namespace GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm
theorem _root_.solution (S T : HSp D) (x y : (AE D)ˣ) : 0 < modFac S T x y :=
  mul_pos (Real.rpow_pos_of_pos (absFin_pos D x) _) (Real.rpow_pos_of_pos (absFin_pos D y) _)
end GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm
