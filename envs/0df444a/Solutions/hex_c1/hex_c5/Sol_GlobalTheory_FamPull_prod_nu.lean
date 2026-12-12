-- Prove2me | solution 1 for GlobalTheory.FamPull.prod_nu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:25:09.566155+00:00
-- url     : https://prove2.me/submissions/b1a1ce48-c9e3-450a-8f71-8b78a0bfce95

import Mathlib
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsFibreIso
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_93.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecScalOneVal
import Theorems.hex_16.hex_de.Thm_GlobalTheory_UT_SymFrame_left_one
import Theorems.hex_4b.hex_e0.Thm_GlobalTheory_UT_SymFrame_left_pow
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FamPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open GlobalTheory.ArcPull
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} {hD : IsPullDeg φ D D'} {F : Type} [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing R') F]
open GlobalTheory.UT GlobalTheory.UT.SymFrame
namespace GlobalTheory.FamPull
theorem _root_.solution {Y : Over (Sp R)} (x : Y ⟶ D.P.A) (n : ℕ) {U : Type} [CommGroup U] (h : (Y.left ⟶ D.P.A.left) → U) :
    ∏ k : Fin 4, h (x.left ≫ ![(𝟙 D.P.A ^ (n + 1)).left, (𝟙 D.P.A ^ n).left, 𝟙 _, (1 : D.P.A ⟶ D.P.A).left] k) ^
      (![1, -1, -(2 * (n : ℤ) + 1), 2 * (n : ℤ) + 1] : Fin 4 → ℤ) k =
    h (x ^ n * x).left * (h (x ^ n).left)⁻¹ * h x.left ^ (-(2 * (n : ℤ) + 1)) *
      h (1 : Y ⟶ D.P.A).left ^ (2 * (n : ℤ) + 1) := by
  rw [Fin.prod_univ_four]
  show h (x.left ≫ (𝟙 D.P.A ^ (n + 1)).left) ^ (1 : ℤ) * h (x.left ≫ (𝟙 D.P.A ^ n).left) ^ (-1 : ℤ) *
    h (x.left ≫ 𝟙 _) ^ (-(2 * (n : ℤ) + 1)) * h (x.left ≫ (1 : D.P.A ⟶ D.P.A).left) ^ (2 * (n : ℤ) + 1) = _
  rw [Category.comp_id, left_pow, left_pow, left_one, zpow_neg_one, zpow_one, pow_succ]
end GlobalTheory.FamPull
