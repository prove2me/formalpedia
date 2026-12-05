-- Prove2me | solution 1 for GlobalTheory.CompRatModel.splitLat_of_q_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:49:31.958899+00:00
-- url     : https://prove2.me/submissions/10e8a49e-3779-4413-93bd-1f4b0af617d3

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_EqZeroOfOppositeSign
import Definitions.hex_d1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCmEllipticCurveWithPeriod
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_2d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDatumSumAndAllSignatures
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_a2.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CmHostRootComplexEqPmSqrt
import Theorems.hex_ca.hex_48.Thm_GlobalTheory_CompRatModel_signs
import Theorems.hex_f9.hex_e4.Thm_GlobalTheory_PeriodNonempty_exists_isPeriod
import Theorems.hex_80.hex_57.Thm_GlobalTheory_PureTypeModel_exists_isTypeFn
import Theorems.hex_fd.hex_47.Thm_GlobalTheory_PureType_lat_eq_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PureType
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CompRatModel
open CompRat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompRatModel
theorem _root_.solution (D : Datum H) (hq : D.q = 0) : SplitLat D ∧
    ∀ (g : ℕ) (ty : Fin g → (E →+* ℂ)) (P : D.La →+ (Fin g → ℂ)) (hP : IsPeriod D ty P),
      IsTypeFn H D.p D.q ty → IsSplit hP := by
  refine ⟨?_, fun g ty P hP hty => by rw [IsSplit, lat_eq_top hP (hq ▸ hty), top_sup_eq]⟩
  obtain ⟨g, ty, hty⟩ := PureTypeModel.exists_isTypeFn H D.p D.q
  obtain ⟨P, hP⟩ := PeriodNonempty.exists_isPeriod E H D g ty hty
  refine ⟨⊤, ⊥, top_sup_eq _, fun a _ b hb => ?_, by rw [finrank_top, D.rank, hq, add_zero], by rw [finrank_bot, hq],
    fun a _ h0 => (signs hP).1 a (lat_eq_top hP (hq ▸ hty) ▸ Submodule.mem_top) h0, fun a ha h0 => absurd ha h0⟩
  rw [(Submodule.mem_bot _).1 hb, map_zero]
end GlobalTheory.CompRatModel
