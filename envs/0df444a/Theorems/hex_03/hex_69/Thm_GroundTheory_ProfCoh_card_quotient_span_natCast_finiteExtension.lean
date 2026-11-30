-- Prove2me | Theorems.hex_03.hex_69.Thm_GroundTheory_ProfCoh_card_quotient_span_natCast_finiteExtension
-- name    : GroundTheory.ProfCoh.card_quotient_span_natCast_finiteExtension
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:43:17.932365+00:00
-- url     : https://prove2.me/theorems/036917b6-04c0-5b92-ac82-4e5e60963ed9
-- title:
--   Prof Coh: card quotient span nat Cast finite Extension
-- statement:
--   The Prof Coh construction uses the card quotient span nat Cast finite Extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/MainCount.lean#L80-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/MainCount.lean#L80-L123

import Mathlib
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Definitions.hex_69.hex_93.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open GroundTheory.LocalField ValuativeRel
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
  [ValuativeExtension K L] [FiniteDimensional K L]

theorem GroundTheory.ProfCoh.card_quotient_span_natCast_finiteExtension (m : ℕ) :
    Nat.card (𝒪[L] ⧸ Ideal.span {(m : 𝒪[L])}) =
      Nat.card (𝒪[K] ⧸ Ideal.span {(m : 𝒪[K])}) ^ Module.finrank K L := by sorry
