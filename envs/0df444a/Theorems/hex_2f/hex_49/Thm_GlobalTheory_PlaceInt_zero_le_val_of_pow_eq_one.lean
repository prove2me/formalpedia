-- Prove2me | Theorems.hex_2f.hex_49.Thm_GlobalTheory_PlaceInt_zero_le_val_of_pow_eq_one
-- name    : GlobalTheory.PlaceInt.zero_le_val_of_pow_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:54:23.59048+00:00
-- url     : https://prove2.me/theorems/2f4984f9-212c-52ee-82b8-a2b5c8a972c8
-- title:
--   Place Int: zero le val of pow eq one
-- statement:
--   The Place Int construction uses the zero le val of pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/SymmetricTorsionTranslateSectionNuNonneg.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/SymmetricTorsionTranslateSectionNuNonneg.lean#L23-L32

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_f2.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ClosedPointWeilPower
import Definitions.hex_d6.hex_32.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PhiPow
import Definitions.hex_80.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ConstBFMul
import Definitions.hex_b4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TwistingStatementsOfLaws
import Definitions.hex_1c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueCompatibleSectionExpansionIntegralFrStatement
import Definitions.hex_b0.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SymmetricLiftActsRootOfUnityOnExpansionsStatement
import Definitions.hex_93.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMulEquivUniformisedPointsUniversal
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_7b.hex_56.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTorsionTranslateSectionNuNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm
open GlobalTheory GlobalTheory.PlaceInt

theorem GlobalTheory.PlaceInt.zero_le_val_of_pow_eq_one {F : Type} [Field F] (v : AddValuation F (WithTop ℚ)) {u : F} {m : ℕ} (hm : 0 < m)
    (hu : u ^ m = 1) : ((0 : ℚ) : WithTop ℚ) ≤ v u := by sorry
