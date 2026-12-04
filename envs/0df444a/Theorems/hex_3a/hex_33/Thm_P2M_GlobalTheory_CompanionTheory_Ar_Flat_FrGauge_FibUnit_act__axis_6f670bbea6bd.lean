-- Prove2me | Theorems.hex_3a.hex_33.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_FibUnit_act__axis_6f670bbea6bd
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_FibUnit_act__axis_6f670bbea6bd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:48:48.903478+00:00
-- url     : https://prove2.me/theorems/3a33c5e0-f12e-5ed2-83f7-1eb60fd0daea
-- title:
--   P2 M Global Theory Companion Theory Ar Flat Fr Gauge Fib Unit act  axis 6f670bbea6bd: P2 M Global Theory Companion Theory Ar Flat Fr Gauge Fib Unit act  axis 6f670bbea6bd
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flat Fr Gauge Fib Unit act  axis 6f670bbea6bd construction uses the P2 M Global Theory Companion Theory Ar Flat Fr Gauge Fib Unit act  axis 6f670bbea6bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UnitTrivialOnBothAxes.lean#L127-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UnitTrivialOnBothAxes.lean#L127-L129

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_1b.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperHasPowerFns
import Definitions.hex_51.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNormalisedGen
import Definitions.hex_5e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsAppTopEqOfEffectiveEpi
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_d4.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitTrivialOnBothAxes
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.FibUnit
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}}
variable {G T : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj T] (i : T ⟶ G) [IsMonHom i]

theorem P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_FibUnit_act__axis_6f670bbea6bd : lift (𝟙 T) (1 : T ⟶ G ⊗ G) ≫ act₁ i = i ≫ lift (𝟙 G) (1 : G ⟶ G) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Flat».«FrGauge».«FibUnit».«act₁_axis» := P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_FibUnit_act__axis_6f670bbea6bd
