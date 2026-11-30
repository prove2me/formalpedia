-- Prove2me | solution 1 for GlobalTheory.FrameBasis.lin_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:34:39.473443+00:00
-- url     : https://prove2.me/submissions/e5800ab3-431d-4b77-b215-cfec24495825

import Mathlib
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
import Definitions.hex_e4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSectionsSpanAffine
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_06.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenConnectedComponentOfNoetherianSpace
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqClosedPointOfNotMemRange
import Definitions.hex_d7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsStableBasOfPullback
import Theorems.hex_7e.hex_97.Thm_GlobalTheory_FrameBasis_sv_pull
import Theorems.hex_94.hex_79.Thm_GlobalTheory_FrameBasis_sv_sum
import Theorems.hex_e4.hex_bb.Thm_GlobalTheory_ThetaAct_sv_ext
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_ThetaAct_sv_smul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FrameBasis
open GlobalTheory.SecAff GlobalTheory.LN GlobalTheory.ThetaAct GlobalTheory.GeomPointSections
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {a : ℤ} {T T' : Over S}
namespace GlobalTheory.FrameBasis
theorem _root_.solution (hL : L.IsLB) (N : ℕ) (h : T' ⟶ T) {n : ℕ} (b : Fin n → LB.Sec (LPow A L (N : ℤ) T))
    (c : Fin n → Γ(T'.left, ⊤)) (s : LB.Sec (LPow A L (N : ℤ) T')) :
    Lin A L N h b c s ↔ SecM.ofSec A s = ∑ i, c i • pull A L N h (SecM.ofSec A (b i)) := by
  have key : ∀ z J, Good L z J → sv (∑ i, c i • pull A L N h (SecM.ofSec A (b i))) (𝟙 _) z J =
      ∑ i, gs (fst T' A).left z ⊤ (c i) * sv (SecM.ofSec A (b i)) (h ▷ A).left z J := fun z J hJ => by
    rw [sv_sum _ _ _ _ hJ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sv_smul _ _ _ _ hJ, sv_pull _ _ _ _ hJ, Category.id_comp, Category.id_comp]
  exact ⟨fun H => sv_ext hL fun z J hJ => (H z J hJ).trans (key z J hJ).symm,
    fun H z J hJ => (congrArg (fun w => sv w (𝟙 _) z J) H).trans (key z J hJ)⟩
end GlobalTheory.FrameBasis
