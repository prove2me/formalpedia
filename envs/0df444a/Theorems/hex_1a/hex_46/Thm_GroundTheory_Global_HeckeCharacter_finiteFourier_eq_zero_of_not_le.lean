-- Prove2me | Theorems.hex_1a.hex_46.Thm_GroundTheory_Global_HeckeCharacter_finiteFourier_eq_zero_of_not_le
-- name    : GroundTheory.Global.HeckeCharacter.finiteFourier_eq_zero_of_not_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:45:26.228298+00:00
-- url     : https://prove2.me/theorems/1a464177-b4d8-5fc9-846a-6dc2c82cb486
-- title:
--   Hecke Character: finite Fourier eq zero of not le
-- statement:
--   The Hecke Character construction uses the finite Fourier eq zero of not le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFourierFinite.lean#L124-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFourierFinite.lean#L124-L146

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

theorem GroundTheory.Global.HeckeCharacter.finiteFourier_eq_zero_of_not_le {y : FiniteAdeleRing (𝓞 K) K} {v : HeightOneSpectrum (𝓞 K)}
    (hy : ¬ Valued.v (y v) ≤ exp (χ.condExp v + differentExp v)) :
    finiteFourier K χ.finiteTestFun y = 0 := by sorry
