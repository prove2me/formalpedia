-- Prove2me | Theorems.hex_1c.hex_f7.Thm_GroundTheory_Global_HeckeCharacter_finiteFourier_finiteTestFun_ne_zero
-- name    : GroundTheory.Global.HeckeCharacter.finiteFourier_finiteTestFun_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:45:29.429697+00:00
-- url     : https://prove2.me/theorems/1cf7902d-2166-5b27-8ca7-e26c9a70d77a
-- title:
--   Hecke Character: finite Fourier finite Test Fun ne zero
-- statement:
--   The Hecke Character construction uses the finite Fourier finite Test Fun ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFourierFinite.lean#L442-L452
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFourierFinite.lean#L442-L452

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

theorem GroundTheory.Global.HeckeCharacter.finiteFourier_finiteTestFun_ne_zero (δ : (FiniteAdeleRing (𝓞 K) K)ˣ)
    (hδ : ∀ v, Valued.v ((δ : FiniteAdeleRing (𝓞 K) K) v) = exp (-(χ.condExp v + differentExp v))) :
    finiteFourier K χ.finiteTestFun ((δ⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) ≠
      0 := by sorry
