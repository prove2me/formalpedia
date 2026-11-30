-- Prove2me | Theorems.hex_06.hex_a5.Thm_GroundTheory_Global_exists_mixedSpace_char_eq
-- name    : GroundTheory.Global.exists_mixedSpace_char_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:44:53.711031+00:00
-- url     : https://prove2.me/theorems/06a51e1e-0624-5526-b1cc-583f66f1bff5
-- title:
--   Global: exists mixed Space char eq
-- statement:
--   The Global construction uses the exists mixed Space char eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharDual.lean#L73-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharDual.lean#L73-L131

import Mathlib
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_6b.hex_41.Def_GroundTheory_GlobalFields_TateThesis_TracePairing
import Definitions.hex_6a.hex_3c.Def_GroundTheory_GlobalFields_TateThesis_ArchChars
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_82.hex_b3.Def_GroundTheory_GlobalFields_Adele_IdeleBasis
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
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
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum NumberField.mixedEmbedding Topology Filter WithZero
open scoped NumberField.AdeleRing _root_.RestrictedProduct FourierTransform
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.exists_mixedSpace_char_eq (χ : AddChar (mixedSpace K) Circle) (hχ : Continuous χ)
    (h1 : ∀ a : 𝓞 K, χ (mixedEmbedding K (algebraMap (𝓞 K) K a)) = 1) :
    ∃ ξ : K, (∀ a : 𝓞 K,
        Algebra.trace ℚ K (ξ * algebraMap (𝓞 K) K a) ∈ (algebraMap ℤ ℚ).range) ∧
      ∀ m : mixedSpace K, χ m = 𝐞 (-mixedTrace K (mixedEmbedding K ξ * m)) := by sorry
