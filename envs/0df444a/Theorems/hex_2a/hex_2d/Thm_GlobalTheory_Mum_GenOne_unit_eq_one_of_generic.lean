-- Prove2me | Theorems.hex_2a.hex_2d.Thm_GlobalTheory_Mum_GenOne_unit_eq_one_of_generic
-- name    : GlobalTheory.Mum.GenOne.unit_eq_one_of_generic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:55:39.880841+00:00
-- url     : https://prove2.me/theorems/2a2d67a1-1b91-528c-a62a-6f5ace6d8573
-- title:
--   Gen One: unit eq one of generic
-- statement:
--   The Gen One construction uses the unit eq one of generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneratorValEqOneOfGenericSpecDomain.lean#L15-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneratorValEqOneOfGenericSpecDomain.lean#L15-L32

import Mathlib
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_ed.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationDegenerationDataUnique
import Definitions.hex_e7.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordLambdaBilinearIntegralCombinations
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratorValEqOneOfGenericSpecDomain
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm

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
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.GenOne

theorem GlobalTheory.Mum.GenOne.unit_eq_one_of_generic (R : Type) [CommRing R] [IsDomain R] (V : (Spec (CommRingCat.of R)).Opens) (hV : V = ⊤)
    (a : Γ(Spec (CommRingCat.of R), V)ˣ) (h : ∀ z, gm (jK R) z V a = 1) : a = 1 := by sorry
