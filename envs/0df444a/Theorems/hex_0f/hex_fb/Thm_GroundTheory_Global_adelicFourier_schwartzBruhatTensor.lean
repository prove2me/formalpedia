-- Prove2me | Theorems.hex_0f.hex_fb.Thm_GroundTheory_Global_adelicFourier_schwartzBruhatTensor
-- name    : GroundTheory.Global.adelicFourier_schwartzBruhatTensor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T10:40:21.566449+00:00
-- url     : https://prove2.me/theorems/0ffbac32-2be0-587f-9d95-616fa1b72674
-- title:
--   Global: adelic Fourier schwartz Bruhat Tensor
-- statement:
--   The Global construction uses the adelic Fourier schwartz Bruhat Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhat.lean#L107-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhat.lean#L107-L119

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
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
open NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure Filter
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.adelicFourier_schwartzBruhatTensor (φ : 𝓢(mixedSpace K, ℂ)) (g : 𝔸ᶠ[K] → ℂ) :
    adelicFourier K (schwartzBruhatTensor φ g) =
      schwartzBruhatTensor (mixedFourierSchwartz K φ) (finiteFourier K g) := by sorry
