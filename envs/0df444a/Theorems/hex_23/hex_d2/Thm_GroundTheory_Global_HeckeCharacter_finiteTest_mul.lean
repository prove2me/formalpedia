-- Prove2me | Theorems.hex_23.hex_d2.Thm_GroundTheory_Global_HeckeCharacter_finiteTest_mul
-- name    : GroundTheory.Global.HeckeCharacter.finiteTest_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:45:36.902957+00:00
-- url     : https://prove2.me/theorems/23d27565-1fa5-5b9c-a3c9-82583319bf50
-- title:
--   Hecke Character: finite Test mul
-- statement:
--   The Hecke Character construction uses the finite Test mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFourierFinite.lean#L156-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFourierFinite.lean#L156-L175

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
open Classical

theorem GroundTheory.Global.HeckeCharacter.finiteTest_mul {v : HeightOneSpectrum (𝓞 K)} (u : (v.adicCompletion K)ˣ)
    (hu : Valued.v (u : v.adicCompletion K) = 1) (x : v.adicCompletion K) :
    χ.finiteTest v (u * x) =
      (if v.asIdeal ∣ χ.conductor then ((χ.localComponent v u : ℂ))⁻¹ else 1) *
        χ.finiteTest v x := by sorry
