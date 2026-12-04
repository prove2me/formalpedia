-- Prove2me | Theorems.hex_18.hex_da.Thm_GlobalTheory_CompRat_Weber_conj_add
-- name    : GlobalTheory.CompRat.Weber.conj_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:46:57.892382+00:00
-- url     : https://prove2.me/theorems/18da3a9f-0c53-5a66-a3b3-b875819ad90f
-- title:
--   Weber: conj add
-- statement:
--   The Weber construction uses the conj add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/CmHostRootComplexEqPmSqrt.lean#L460-L469
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/CmHostRootComplexEqPmSqrt.lean#L460-L469

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_b4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsWeierstrassCoordinatesOnLine
import Definitions.hex_fa.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolarisedAbelianSchemeLieBasisInvariants
import Definitions.hex_ad.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeDeterminedByInvariants
import Definitions.hex_80.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_OverHomEqIffForallIsAlgClosedAlgebra
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_ef.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmHostRootComplexEqPmSqrt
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CompRat GlobalTheory.CompRat.Weber
open GlobalTheory.WeierstrassCurve GlobalTheory.UnifCoord GlobalTheory.PeriodicWeierstrass Filter Topology PeriodPair
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : Host E} (C : Curve H)
variable {C} {τ : ℂ ≃+* ℂ} {io : C.P.A.left ⟶ C.P.A.left}
  (h : IsGrpPullback C.P.A C.P.A (spMap (τ : ℂ →+* ℂ)) io)
include h

theorem GlobalTheory.CompRat.Weber.conj_add {z w z' w' : ℂ} (hz : C.pt z ≫ io = spMap (τ : ℂ →+* ℂ) ≫ C.pt z')
    (hw : C.pt w ≫ io = spMap (τ : ℂ →+* ℂ) ≫ C.pt w') :
    C.pt (z + w) ≫ io = spMap (τ : ℂ →+* ℂ) ≫ C.pt (z' + w') := by sorry
