-- Prove2me | Theorems.hex_0d.hex_12.Thm_GroundTheory_Global_HeckeCharacter_twistCoeff_asIdeal_of_not_dvd
-- name    : GroundTheory.Global.HeckeCharacter.twistCoeff_asIdeal_of_not_dvd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:49.925779+00:00
-- url     : https://prove2.me/theorems/0d120500-0a52-5e27-ab67-f32846f2736c
-- title:
--   Hecke Character: twist Coeff as Ideal of not dvd
-- statement:
--   The Hecke Character construction uses the twist Coeff as Ideal of not dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/NonvanishingLandau.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/NonvanishingLandau.lean#L71-L76

import Mathlib
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_55.hex_a8.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingDivisorSum
import Definitions.hex_1d.hex_20.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingLandau
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Complex Topology
  Filter Ideal
open scoped ComplexOrder
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)

theorem GroundTheory.Global.HeckeCharacter.twistCoeff_asIdeal_of_not_dvd (t : ℝ) {v : HeightOneSpectrum (𝓞 K)}
    (hv : ¬ v.asIdeal ∣ χ.conductor) {π : (v.adicCompletion K)ˣ}
    (hπ : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1 : ℤ)) :
    χ.twistCoeff t v.asIdeal = χ.toIdele (finiteEmbedding v π) *
      ((ideleModule K (finiteEmbedding v π) : ℝ) : ℂ) ^ ((t : ℂ) * I) := by sorry
