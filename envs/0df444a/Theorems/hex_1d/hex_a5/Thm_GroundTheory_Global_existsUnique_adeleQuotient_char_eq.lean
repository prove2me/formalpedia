-- Prove2me | Theorems.hex_1d.hex_a5.Thm_GroundTheory_Global_existsUnique_adeleQuotient_char_eq
-- name    : GroundTheory.Global.existsUnique_adeleQuotient_char_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:18:16.393803+00:00
-- url     : https://prove2.me/theorems/1da58d41-3f4c-4817-bef0-f327d1645f6f
-- title:
--   Global: exists Unique adele Quotient char eq
-- statement:
--   The Global construction uses the exists Unique adele Quotient char eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharDual.lean#L347-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharDual.lean#L347-L356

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

theorem GroundTheory.Global.existsUnique_adeleQuotient_char_eq (χ : AddChar (AdeleQuotient K) Circle)
    (hχ : Continuous χ) :
    ∃! ξ : K, ∀ x : 𝔸[K],
      χ (QuotientAddGroup.mk x) = adelicChar K (algebraMap K 𝔸[K] ξ * x) := by sorry
