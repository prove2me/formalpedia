-- Prove2me | Theorems.hex_44.hex_c5.Thm_GroundTheory_Global_HeckeCharacter_one_le_norm_dedekindZeta_pow_mul
-- name    : GroundTheory.Global.HeckeCharacter.one_le_norm_dedekindZeta_pow_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:36.406891+00:00
-- url     : https://prove2.me/theorems/44c53fab-bbe6-529d-9747-4f4b6214a1dd
-- title:
--   Hecke Character: one le norm dedekind Zeta pow mul
-- statement:
--   The Hecke Character construction uses the one le norm dedekind Zeta pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/NonvanishingPrimes.lean#L161-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/NonvanishingPrimes.lean#L161-L211

import Mathlib
import Definitions.hex_ca.hex_a0.Def_GroundTheory_GlobalFields_TateThesis_DedekindZetaContinuation
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Complex Topology Filter
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)

theorem GroundTheory.Global.HeckeCharacter.one_le_norm_dedekindZeta_pow_mul {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖dedekindZeta K σ ^ 3 * χ.LFunction (σ + t * I) ^ 4 *
      (χ ^ 2).LFunction (σ + 2 * t * I)‖ := by sorry
