-- Prove2me | Theorems.hex_45.hex_d4.Thm_GroundTheory_Global_HeckeCharacter_finiteFourier_units_mul
-- name    : GroundTheory.Global.HeckeCharacter.finiteFourier_units_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:52:15.772059+00:00
-- url     : https://prove2.me/theorems/45d4803b-8322-5c1e-8c4e-9a64e005ad0a
-- title:
--   Hecke Character: finite Fourier units mul
-- statement:
--   The Hecke Character construction uses the finite Fourier units mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFourierFinite.lean#L219-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFourierFinite.lean#L219-L238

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

theorem GroundTheory.Global.HeckeCharacter.finiteFourier_units_mul (u : (FiniteAdeleRing (𝓞 K) K)ˣ)
    (hu : ∀ v, Valued.v ((u : FiniteAdeleRing (𝓞 K) K) v) = 1) (y : FiniteAdeleRing (𝓞 K) K) :
    finiteFourier K χ.finiteTestFun ((u : FiniteAdeleRing (𝓞 K) K) * y) =
      χ.conductorChar u * finiteFourier K χ.finiteTestFun y := by sorry
