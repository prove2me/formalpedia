-- Prove2me | Theorems.hex_26.hex_a2.Thm_GroundTheory_Global_HeckeCharacter_multiplicity_conductor
-- name    : GroundTheory.Global.HeckeCharacter.multiplicity_conductor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:45:23.979935+00:00
-- url     : https://prove2.me/theorems/26a29f40-ff07-57c8-b630-5d85e4c03229
-- title:
--   Hecke Character: multiplicity conductor
-- statement:
--   The Hecke Character construction uses the multiplicity conductor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFourierFinite.lean#L240-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFourierFinite.lean#L240-L243

import Mathlib
import Definitions.hex_d8.hex_ae.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInverse
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology Filter
  MeasureTheory WithZero
open scoped NumberField.AdeleRing nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)

theorem GroundTheory.Global.HeckeCharacter.multiplicity_conductor (v : HeightOneSpectrum (𝓞 K)) :
    multiplicity v.asIdeal χ.conductor = conductorExponentAt (χ.toIdele.comp ofFinite) v := by sorry
