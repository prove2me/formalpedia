-- Prove2me | solution 1 for GlobalTheory.ZH.RealModel.pt_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:34:05.339522+00:00
-- url     : https://prove2.me/submissions/7a7da5c4-8baa-4c9e-8fb2-b3c1a7a9cc87

import Mathlib
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_f7.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LabKerUnique
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G.Out Classical
open GlobalTheory.ZH.RealModel
open Inh
variable (B : Scheme.{0})
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
variable {S : ThetaSys o Ω} (ρ : S.Real)
namespace GlobalTheory.ZH.RealModel
theorem _root_.solution : Function.Injective ρ.pt := by
  intro a b hab
  let x : Sp (AlgebraicClosure Ω) ⟶ Sp S.R := spMap ((algebraMap Ω (AlgebraicClosure Ω)).comp S.R.val.toRingHom)
  have ht : ρ.pt a ^ (S.r * S.N) = 1 := (ρ.fr_tors a).1
  obtain ⟨c, -, hc⟩ := ρ.pt_bij (AlgebraicClosure Ω) x
    ((Over.homMk x (by simp) : Over.mk x ⟶ baseOver (Sp S.R)) ≫ ρ.pt a)
    (by rw [← MonObj.comp_pow, ht, MonObj.comp_one])
  exact (hc a rfl).trans (hc b (by rw [hab])).symm
end GlobalTheory.ZH.RealModel
