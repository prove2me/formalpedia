-- Prove2me | Theorems.hex_19.hex_43.Thm_GroundTheory_Global_exists_summable_bound_adelicFourier_inv_smul_algebraMap
-- name    : GroundTheory.Global.exists_summable_bound_adelicFourier_inv_smul_algebraMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:45:00.877137+00:00
-- url     : https://prove2.me/theorems/1943ae67-4ff1-5e93-85a0-a41817292a1c
-- title:
--   Global: exists summable bound adelic Fourier inv smul algebra Map
-- statement:
--   The Global construction uses the exists summable bound adelic Fourier inv smul algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelePoissonUniform.lean#L203-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelePoissonUniform.lean#L203-L209

import Mathlib
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.exists_summable_bound_adelicFourier_inv_smul_algebraMap {F : 𝔸[K] → ℂ}
    (hF : F ∈ schwartzBruhat K) {C : Set (IdeleGroup K)} (hC : IsCompact C) :
    ∃ u : K → ℝ, Summable u ∧ ∀ a ∈ C, ∀ ξ : K,
      ‖adelicFourier K F (a⁻¹ • algebraMap K 𝔸[K] ξ)‖ ≤ u ξ := by sorry
