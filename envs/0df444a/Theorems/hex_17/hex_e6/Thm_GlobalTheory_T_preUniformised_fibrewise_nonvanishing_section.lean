-- Prove2me | Theorems.hex_17.hex_e6.Thm_GlobalTheory_T_preUniformised_fibrewise_nonvanishing_section
-- name    : GlobalTheory.T.preUniformised_fibrewise_nonvanishing_section
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:04:24.646082+00:00
-- url     : https://prove2.me/theorems/17e6d014-88bf-55f3-8630-4dc320362bde
-- title:
--   T: pre Uniformised fibrewise nonvanishing section
-- statement:
--   The T construction uses the pre Uniformised fibrewise nonvanishing section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PreUniformisedFibrewiseNonvanishingSectionStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PreUniformisedFibrewiseNonvanishingSectionStatement.lean#L12-L13

import Mathlib
import Definitions.hex_15.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreUniformisedFibrewiseNonvanishingSection
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_6f.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreUniformisedFibrewiseNonvanishingSectionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.preUniformised_fibrewise_nonvanishing_section : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D : DegPre R) (A : PolAV (Sp (FractionRing R))) (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (U : GlobalTheory.UU.PreU (maximalIdeal R) D A G), EvenOn U.P → GlobalTheory.LN.ThetaNZ G U.P.L.L := by sorry
