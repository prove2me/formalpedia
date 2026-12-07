-- Prove2me | solution 2 for GlobalTheory.AnPer.Fam.transl_deg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:16:46.912564+00:00
-- url     : https://prove2.me/submissions/334f2c47-cd13-43dd-b4f6-c23ddd4b6f4b

import Mathlib
import Definitions.hex_cf.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FderivFnCongr
import Definitions.hex_92.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CommAlgFunctorCoboundaryZeroMemCocyclesOne
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TopologicalSpace Filter Topology
open GlobalTheory GlobalTheory.AnPer
open CategoryTheory GlobalTheory.CatCoh
variable {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ]
theorem solution (F : Fam I g Λ) (l : Λ) : (F.transl l).deg = l := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
