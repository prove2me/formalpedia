-- Prove2me | solution 2 for GlobalTheory.SummandDual.right_nondeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:14:21.799306+00:00
-- url     : https://prove2.me/submissions/f3993d1c-0c86-4fa0-97ed-3efd5d628a8f

import Mathlib
import Definitions.hex_17.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSummandTw
import Definitions.hex_f7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentiallyCrystallineModuleEqCrystallineRestric
import Definitions.hex_f4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualFamiliesContinuous
import Definitions.hex_d7.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseFont
import Definitions.hex_c0.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankEqOfNondegenerate
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentialFamilySummandRestriction
import Theorems.hex_63.hex_90.Thm_GlobalTheory_SummandDual_eq_zero_of_pr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition GlobalTheory.Pass.LocDual
noncomputable section
open GlobalTheory GlobalTheory.SummandDual
variable {LL : Type} [Field LL] {a n : ℕ}
namespace GlobalTheory.SummandDual
theorem _root_.solution (R C : Submodule LL (Fin a → Fin n → LL)) (hRC : IsCompl R C) (u' : Fin a → Fin n → LL)
    (hu' : u' ∈ ann C) (h : ∀ u ∈ R, pr LL a n u u' = 0) : u' = 0 := by
  apply eq_zero_of_pr
  intro u
  have hu : u ∈ R ⊔ C := by rw [hRC.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hu
  rw [map_add, LinearMap.add_apply, h y hy, hu' z hz, add_zero]
end GlobalTheory.SummandDual
