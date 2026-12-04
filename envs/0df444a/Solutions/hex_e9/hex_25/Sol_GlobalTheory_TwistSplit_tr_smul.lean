-- Prove2me | solution 1 for GlobalTheory.TwistSplit.tr_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:59:46.134155+00:00
-- url     : https://prove2.me/submissions/40fd519e-9f2b-458b-a579-42f2129010f4

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_45.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsHaveFiniteDimensionInvarianceIsomorphism
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_9f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyEquivPiOfWeights
import Definitions.hex_1a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenTranslEqPairing
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_d7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinrankSectionsPullbackMulByNTwists
import Theorems.hex_72.hex_f1.Thm_GlobalTheory_TwistSplit_pull_ext
import Theorems.hex_00.hex_30.Thm_GlobalTheory_TwistSplit_pv_tr
import Theorems.hex_03.hex_2e.Thm_GlobalTheory_TwistSplit_pv_smul
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed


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
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.TwistSplit
open GlobalTheory.MulSplit GlobalTheory.SecDim
variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {M N : LB X} {q : Y ⟶ X}
namespace GlobalTheory.TwistSplit
theorem _root_.solution (p : Y ⟶ Sp K) {τ : Y ⟶ Y} (h : τ ≫ q = q) (hp : τ ≫ p = p) (a : K) (s : (M.pull q).Sec) :
    tr h (constHom p a • s) = constHom p a • tr h s :=
  pull_ext fun y i hy => by
    have hy' : q ((𝟙 Y ≫ τ) y) ∈ M.U i := (congrArg (fun t => t y ∈ M.U i) h).mpr hy
    rw [pv_tr h _ (𝟙 Y) y hy, pv_smul p a _ (𝟙 Y) y hy, pv_smul p a _ (𝟙 Y ≫ τ) y hy', pv_tr h _ (𝟙 Y) y hy,
      Category.assoc, hp]
end GlobalTheory.TwistSplit
