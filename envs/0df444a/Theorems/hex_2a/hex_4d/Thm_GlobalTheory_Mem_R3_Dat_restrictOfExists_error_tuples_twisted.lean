-- Prove2me | Theorems.hex_2a.hex_4d.Thm_GlobalTheory_Mem_R3_Dat_restrictOfExists_error_tuples_twisted
-- name    : GlobalTheory.Mem.R3.Dat.restrictOfExists_error_tuples_twisted
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:37:42.6128+00:00
-- url     : https://prove2.me/theorems/2a4d3ace-d821-5996-9fea-777e8800546b
-- title:
--   Dat: restrict Of Exists error tuples twisted
-- statement:
--   The Dat construction uses the restrict Of Exists error tuples twisted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ComplexSidePlacesIffMemNonzeroIndexPlaces.lean#L182-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ComplexSidePlacesIffMemNonzeroIndexPlaces.lean#L182-L183

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_InGeoIff
import Definitions.hex_ab.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_VolumeLeOfTrivialFirstPair
import Definitions.hex_15.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_InclUInjective
import Definitions.hex_2e.hex_10.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DefiniteSideNonzeroIndexPlacesAnyColumnsScale
import Definitions.hex_35.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_InGeoGeoScalIff
import Definitions.hex_f6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ComplexSidePlacesIffMemNonzeroIndexPlaces
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.Cx GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Stages} {px : PreX X.B.toPre} {I : ColIn X.B px} {hX : X.B.fields.Ok} {T : Top.TwDat X.B}
  {Wt Wt' : Set X.B.places.Pl} (z : Dat X I hX T Wt)
open GlobalTheory.Mem.R3.Dat
variable (F0 : HeightOneSpectrum (𝓞 X.toD7.what₂.LL) → Fin X.toD7.R.m → ℝ)
variable (e : z.R.toRealDat.ExAt) (h : Wt' ⊆ Wt) (hc : ConjStable X Wt')
set_option maxHeartbeats 2000000

theorem GlobalTheory.Mem.R3.Dat.restrictOfExists_error_tuples_twisted : (z.restrictE e Wt' h hc).R.err0 = z.R.err0 ∧ (z.restrictE e Wt' h hc).R.mu = z.resMu h ∧
    (z.restrictE e Wt' h hc).R.twPl = z.resTw Wt' := by sorry
