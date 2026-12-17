-- Prove2me | Theorems.hex_22.hex_7f.Thm_GlobalTheory_isJacobsonRing_int_of_dim_one
-- name    : GlobalTheory.isJacobsonRing_int_of_dim_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:42:07.696307+00:00
-- url     : https://prove2.me/theorems/227f8707-2a9d-52cd-9212-15f3688ca32b
-- title:
--   Global Theory: is Jacobson Ring int of dim one
-- statement:
--   The Global Theory construction uses the is Jacobson Ring int of dim one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTraitFiniteResidueCharZeroAvoiding.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTraitFiniteResidueCharZeroAvoiding.lean#L14-L26

import Mathlib
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_16.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeNotMemRingKrullDimQuotientEqOneStatement
import Definitions.hex_cd.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidueFieldMapAdicCompletionSurjective
import Definitions.hex_60.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitFiniteResidueCharZeroAvoiding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
open GlobalTheory

theorem GlobalTheory.isJacobsonRing_int_of_dim_one : IsJacobsonRing ℤ := by sorry
