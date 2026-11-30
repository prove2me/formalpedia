-- Prove2me | Theorems.hex_22.hex_41.Thm_DiscreteGroups_sglob_DzType_Kon_charSum
-- name    : DiscreteGroups.sglob.DzType.Kon.charSum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:36:39.679597+00:00
-- url     : https://prove2.me/theorems/2241a0f8-79e0-5175-947c-b941b45932c4
-- title:
--   Kon: char Sum
-- statement:
--   The Kon construction uses the char Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzKOrb.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzKOrb.lean#L17-L27

import Mathlib
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_eb.hex_de.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKOrb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.GLq GlobalTheory.Published
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Kon
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem DiscreteGroups.sglob.DzType.Kon.charSum (χ : Kˣ →* ℂˣ) :
    ∑ z : Kˣ, ((χ z : ℂˣ) : ℂ) = if χ = 1 then (Fintype.card Kˣ : ℂ) else 0 := by sorry
