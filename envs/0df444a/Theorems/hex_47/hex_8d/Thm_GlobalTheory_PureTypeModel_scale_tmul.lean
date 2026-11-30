-- Prove2me | Theorems.hex_47.hex_8d.Thm_GlobalTheory_PureTypeModel_scale_tmul
-- name    : GlobalTheory.PureTypeModel.scale_tmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:13:14.256361+00:00
-- url     : https://prove2.me/theorems/478dab34-0143-4cfa-b94e-1e76bf856d8a
-- title:
--   Pure Type Model: scale tmul
-- statement:
--   The Pure Type Model construction uses the scale tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PrincipalLattices/EqZeroOfOppositeSign.lean#L209-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PrincipalLattices/EqZeroOfOppositeSign.lean#L209-L210

import Mathlib
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ToMatrixTrFormBaseChange
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_EqZeroOfOppositeSign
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.PureTypeModel
open PureType
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
open HostModel PeriodNonempty
open scoped TensorProduct

theorem GlobalTheory.PureTypeModel.scale_tmul (s t r : ℝ) (u : HypLattice H) :
    scale H s t (r ⊗ₜ u) = s • r ⊗ₜ (u.1, 0) + t • r ⊗ₜ (0, u.2) := by sorry
