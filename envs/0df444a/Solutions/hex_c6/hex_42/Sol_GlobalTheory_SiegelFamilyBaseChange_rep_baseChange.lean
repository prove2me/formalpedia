-- Prove2me | solution 1 for GlobalTheory.SiegelFamilyBaseChange.rep_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:29:10.278156+00:00
-- url     : https://prove2.me/submissions/3d632abc-4925-4b50-9408-f0b3f8c159fd

import Mathlib
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_3b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrincipalSiegelOfGenericPrincipalSpecialAmpleStatement
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPrePullbackPrincipalRingChange
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_76.hex_34.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSiegelFamilyLocalisedCyclotomicIntegers
import Theorems.hex_14.hex_d8.Thm_GlobalTheory_SiegelFamilyBaseChange_pb_iff
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM GlobalTheory.SiegelRingChange
noncomputable section
open GlobalTheory GlobalTheory.SiegelFamilyBaseChange
variable {h k : ℕ} {o B : Type} [CommRing o] [CommRing B] {ζ : o} {ζ' : B}
namespace GlobalTheory.SiegelFamilyBaseChange
theorem _root_.solution (F : SFam h k ζ) (j : o →+* B) (hj : j ζ = ζ')
    (U : SiegPre h k ζ' (pullback.snd F.s (spMap j))) (hU : SiegPB U F.univ (pullback.fst F.s (spMap j)))
    {S : Scheme.{0}} (s' : S ⟶ Sp B) (c : SiegPre h k ζ' s') (hr : IsReduced S)
    (hd : Dense {x : S | ((s' ≫ spMap j) x).asIdeal = ⊥}) (hp : c.Principal) :
    ∃ f : S ⟶ pullback F.s (spMap j), f ≫ pullback.snd F.s (spMap j) = s' ∧ SiegPB c U f := by
  obtain ⟨g, hg, H⟩ := F.rep S _ (down j hj c) hr hd hp
  refine ⟨pullback.lift g s' hg, pullback.lift_snd _ _ _, (pb_iff hU c _).2 ?_⟩
  rw [pullback.lift_fst]
  exact H
end GlobalTheory.SiegelFamilyBaseChange
