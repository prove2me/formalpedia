-- Prove2me | solution 1 for GlobalTheory.GoodPoint.exists_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:56:57.187903+00:00
-- url     : https://prove2.me/submissions/454131fd-bdf6-4ee4-9169-d24fc8e2edf0

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_0e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GoodPtOfIrredOfMulPull
import Theorems.hex_43.hex_d4.Thm_GlobalTheory_GoodPoint_comp_mulA
import Theorems.hex_41.hex_97.Thm_GlobalTheory_exists_section_of_etale
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.GoodPoint
variable {K : Type} [Field K]
variable [IsAlgClosed K] (P : PolAV (Spec (CommRingCat.of K))) (n : ℕ) [Etale (mulA P.A n).left]
  [Surjective (mulA P.A n).left]
namespace GlobalTheory.GoodPoint
theorem _root_.solution (a : baseOver (Spec (CommRingCat.of K)) ⟶ P.A) :
    ∃ b : baseOver (Spec (CommRingCat.of K)) ⟶ P.A, b ^ n = a := by
  obtain ⟨y, -⟩ := (pullback.snd (mulA P.A n).left a.left).surjective (IsLocalRing.closedPoint K)
  obtain ⟨s, hs, -⟩ := exists_section_of_etale (K := K) (pullback.snd (mulA P.A n).left a.left) y
  have e : (s ≫ pullback.fst (mulA P.A n).left a.left) ≫ (mulA P.A n).left = a.left := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ a.left) hs).trans (Category.id_comp _)
  refine ⟨Over.homMk (s ≫ pullback.fst (mulA P.A n).left a.left) ?_, ?_⟩
  · rw [← Over.w (mulA P.A n), ← Category.assoc]
    exact (congrArg (· ≫ P.A.hom) e).trans (Over.w a)
  · rw [← comp_mulA]
    exact Over.OverMorphism.ext e
end GlobalTheory.GoodPoint
