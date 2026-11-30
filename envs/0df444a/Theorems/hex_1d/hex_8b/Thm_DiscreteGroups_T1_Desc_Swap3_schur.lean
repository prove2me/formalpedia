-- Prove2me | Theorems.hex_1d.hex_8b.Thm_DiscreteGroups_T1_Desc_Swap3_schur
-- name    : DiscreteGroups.T1.Desc.Swap3.schur
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:11:47.697132+00:00
-- url     : https://prove2.me/theorems/1d8b4213-c8fa-4cf5-b34a-3067b6bbe6d8
-- title:
--   Swap3: schur
-- statement:
--   The Swap3 construction uses the schur property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/TraceUnique.lean#L18-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/TraceUnique.lean#L18-L36

import Mathlib
import Definitions.hex_7f.hex_e6.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_TraceUniqueMatrix
import Definitions.hex_e0.hex_d2.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_TraceUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
noncomputable section
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.Desc DiscreteGroups.T1.Desc.Swap3
open DiscreteGroups.T1.Desc.TraceUniqueU3
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]

theorem DiscreteGroups.T1.Desc.Swap3.schur [Nontrivial Y] (S : Set (Module.End ℂ Y))
    (hirr : ∀ W : Submodule ℂ Y, (∀ g ∈ S, ∀ y ∈ W, g y ∈ W) → W = ⊥ ∨ W = ⊤)
    (z : Module.End ℂ Y) (hz : ∀ g ∈ S, Commute z g) : ∃ μ : ℂ, ∀ y, z y = μ • y := by sorry
