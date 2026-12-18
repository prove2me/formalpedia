-- Prove2me | Theorems.hex_1a.hex_0f.Thm_GlobalTheory_ObjSpread_exists_sections
-- name    : GlobalTheory.ObjSpread.exists_sections
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T01:17:15.277473+00:00
-- url     : https://prove2.me/theorems/1a0fa2f1-6ff5-526b-a3dc-b71f79f31e73
-- title:
--   Obj Spread: exists sections
-- statement:
--   The Obj Spread construction uses the exists sections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryModuliObjectSpreadNormalDomain.lean#L127-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryModuliObjectSpreadNormalDomain.lean#L127-L151

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_3a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantConditionSpreadsFromGeometricPointStatement
import Definitions.hex_22.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelIsometryOfPointStatement
import Definitions.hex_d8.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackSelf
import Definitions.hex_de.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsPELTripleOfDenseFibres
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_12.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionIsometryPrimitiveRootBijectiveModN
import Definitions.hex_40.hex_af.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TateIsometryOfFiniteLevelIsometries
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_5b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryModuliObjectSpreadNormalDomain
import Theorems.hex_47.hex_cb.Thm_GlobalTheory_AbLocusOpen_exists_sections
import Theorems.hex_f7.hex_ce.Thm_GlobalTheory_TupleGlue_exists_sections
import Theorems.hex_9f.hex_11.Thm_GlobalTheory_ZH_GradedCharts_exists_sections
import Theorems.hex_d7.hex_4a.Thm_GlobalTheory_ZH_PowSec_exists_sections

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ObjSpread
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
variable {l : Geo.Tor.Level H}

theorem GlobalTheory.ObjSpread.exists_sections {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    (G : Over (Sp A)) [GrpObj G] [IsCommMonObj G] (hG : IsAbelianScheme G) {n : ℕ} (hn : IsUnit (n : A))
    (hT : GlobalTheory.TChart.TorsRat G n) {K : Type} [Field K] {f : Sp K ⟶ Sp A} {G' : Over (Sp K)} [GrpObj G']
    {φ : G'.left ⟶ G.left} (hφ : IsGrpPullback G' G f φ) {L : Type} [Add L] (u : L → (𝟙_ (Over (Sp K)) ⟶ G'))
    (hu : ∀ a, u a ^ n = 1) (hadd : ∀ a c, u (a + c) = u a * u c) :
    ∃ σ : L → (𝟙_ (Over (Sp A)) ⟶ G), (∀ a, σ a ^ n = 1) ∧ (∀ a c, σ (a + c) = σ a * σ c) ∧
      (∀ a, u a = 1 → σ a = 1) ∧ ∀ a, (u a).left ≫ φ = f ≫ (σ a).left := by sorry
