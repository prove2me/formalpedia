-- Prove2me | Theorems.hex_05.hex_28.Thm_GlobalTheory_ThFamRead_mem_intU
-- name    : GlobalTheory.ThFamRead.mem_intU
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:03:20.519322+00:00
-- url     : https://prove2.me/theorems/05283a9d-a510-5967-befd-20e860145375
-- title:
--   Th Fam Read: mem int U
-- statement:
--   The Th Fam Read construction uses the mem int U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEvenCubicIntegralReadingOfTrivialisations.lean#L132-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEvenCubicIntegralReadingOfTrivialisations.lean#L132-L136

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_32.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PtR
import Definitions.hex_b4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrder
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Definitions.hex_d2.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenCubicIntegralReadingOfTrivialisations
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_38.hex_63.Thm_GlobalTheory_TorsFrameInt_mem_intU
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.ThFamRead
variable {R : Type} [CommRing R] [IsDomain R]

theorem GlobalTheory.ThFamRead.mem_intU {z : (TK R).left} {x : ((TK R).left.presheaf.stalk z)ˣ} (hx : x ∈ GlobalTheory.BetaAdd.intU z) :
    ∃ u : Rˣ, x = GlobalTheory.ThFam.unitAt (𝟙 (Spec (CommRingCat.of (FractionRing R)))) z
      (Units.map (algebraMap R (FractionRing R)).toMonoidHom u) := by sorry
