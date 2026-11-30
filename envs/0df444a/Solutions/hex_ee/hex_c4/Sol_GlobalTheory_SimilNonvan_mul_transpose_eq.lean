-- Prove2me | solution 1 for GlobalTheory.SimilNonvan.mul_transpose_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:20:11.023222+00:00
-- url     : https://prove2.me/submissions/0d237ff6-72ea-4c30-bf1d-fd9a6ec2e712

import Mathlib
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_4a.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionDivision
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_18.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsPointThetaPullbacksIsUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.SimilNonvan
namespace GlobalTheory.SimilNonvan
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] {al : Matrix n n ℤ} {m : ℤ} (hm : m ≠ 0)
    (h : al.transpose * al = m • (1 : Matrix n n ℤ)) : al * al.transpose = m • (1 : Matrix n n ℤ) := by
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  have hm' : (m : ℚ) ≠ 0 := Int.cast_ne_zero.2 hm
  have e : ∀ B : Matrix n n ℤ, B = m • (1 : Matrix n n ℤ) ↔ (m : ℚ)⁻¹ • B.map f = 1 := fun B => by
    rw [inv_smul_eq_iff₀ hm']
    constructor
    · rintro rfl
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp [f]
    · intro hB
      ext i j
      have := congrFun (congrFun hB i) j
      apply Int.cast_injective (α := ℚ)
      by_cases hij : i = j <;> simpa [f, Matrix.one_apply, hij] using this
  rw [e, Matrix.map_mul] at h ⊢
  rw [← Matrix.smul_mul] at h
  rw [← Matrix.mul_smul]
  exact mul_eq_one_comm.1 h
end GlobalTheory.SimilNonvan
