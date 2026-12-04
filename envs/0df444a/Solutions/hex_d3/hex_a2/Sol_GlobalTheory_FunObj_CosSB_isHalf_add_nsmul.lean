-- Prove2me | solution 1 for GlobalTheory.FunObj.CosSB.isHalf_add_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:27:06.470248+00:00
-- url     : https://prove2.me/submissions/8f14b958-2500-4e37-95a0-a469f4839387

import Mathlib
import Definitions.hex_5f.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSBArgs
import Definitions.hex_cd.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorSmallCosetHalfIsSchwartzBruhat
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory ValuativeRel
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.CosSB
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV GlobalTheory.LatVac
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7}
variable {a b : ℕ}
namespace GlobalTheory.FunObj.CosSB
theorem _root_.solution {e : AE D} {t u : Mx D b a} (k : ℕ) (hu : IsHalf e u) : IsHalf e (t + k • u) ↔ IsHalf e t := by
  have h : ∀ i j, e * (t + k • u) i j = e * t i j + k • u i j := fun i j => by
    rw [Matrix.add_apply, Matrix.smul_apply, nsmul_eq_mul, mul_add, mul_left_comm, hu i j]
  unfold IsHalf
  refine forall₂_congr fun i j => ?_
  rw [h, Matrix.add_apply, Matrix.smul_apply, add_left_inj]
end GlobalTheory.FunObj.CosSB
