-- Prove2me | Theorems.hex_0a.hex_70.Thm_GlobalTheory_SharpPeriods_exists_matrix_action
-- name    : GlobalTheory.SharpPeriods.exists_matrix_action
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:32:38.359362+00:00
-- url     : https://prove2.me/theorems/0a70ced9-94d2-5a15-88e0-123b8f56a397
-- title:
--   Sharp Periods: exists matrix action
-- statement:
--   The Sharp Periods construction uses the exists matrix action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsPeriodsEighthPowerEvenUnimodularBundle.lean#L40-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsPeriodsEighthPowerEvenUnimodularBundle.lean#L40-L81

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_19.hex_12.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeLineBundleAdjointIffHermFormAdjointStatement
import Definitions.hex_80.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TransportThetaLevelUniformisationCoordinates
import Definitions.hex_df.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLatticeUniformisationOfPrimTheta
import Definitions.hex_a2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EighthPowerIntegerMatrixPrimitiveAdjointStatement
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BijectiveTensorOmegaStd
import Definitions.hex_a3.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_E8SharpClassPrimitiveIsoClosed
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsEquivPiRangeOfMatrixUnits
import Definitions.hex_9e.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearLiftOfIsMonHomPolAV
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_RiemannFormBijectiveOfWeilNondeg
import Definitions.hex_e5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPeriodsEighthPowerEvenUnimodularBundle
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
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.SharpPeriods
variable {S : Scheme.{0}} {A B : Over S} [GrpObj A] [GrpObj B] [IsCommMonObj B]

theorem GlobalTheory.SharpPeriods.exists_matrix_action {n : ℕ} (pr : Fin n → (A ⟶ B)) (hpr : ∀ u, IsMonHom (pr u))
    (hu : ∀ (T : Over S) (y : Fin n → (T ⟶ B)), ∃! x : T ⟶ A, ∀ u, x ≫ pr u = y u) :
    ∃ α : Matrix (Fin n) (Fin n) ℤ → (A ⟶ A), (∀ m u, α m ≫ pr u = ∏ v, pr v ^ m u v) ∧
      (∀ m, IsMonHom (α m)) ∧ α 1 = 𝟙 A ∧ (∀ m m', α (m * m') = α m' ≫ α m) ∧
      ∀ m m', α (m + m') = α m * α m' := by sorry
