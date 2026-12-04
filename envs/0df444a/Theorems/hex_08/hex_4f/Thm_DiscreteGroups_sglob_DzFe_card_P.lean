-- Prove2me | Theorems.hex_08.hex_4f.Thm_DiscreteGroups_sglob_DzFe_card_P
-- name    : DiscreteGroups.sglob.DzFe.card_P
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:29:07.978647+00:00
-- url     : https://prove2.me/theorems/084f604d-66fa-5303-b80b-580a100679e3
-- title:
--   Dz Fe: card P
-- statement:
--   The Dz Fe construction uses the card P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/RhoInvMulSelf.lean#L99-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/RhoInvMulSelf.lean#L99-L103

import Mathlib
import Definitions.hex_08.hex_e6.Def_Development_DiscreteGroups_GlobalIrreducibility_IsRowFixConj
import Definitions.hex_3d.hex_a6.Def_Development_DiscreteGroups_GlobalIrreducibility_RhoInvMulSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open GlobalTheory.GLq GlobalTheory.Whittaker GlobalTheory.SmGL Matrix
open scoped Classical
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime] {m : ℕ}

theorem DiscreteGroups.sglob.DzFe.card_P (j : ℕ) :
    Fintype.card ((SIdx m → ZMod g) × (ZMod g)ˣ × (WIdx m j → ZMod g)) =
      g ^ Fintype.card (SIdx m) * (g - 1) * g ^ Fintype.card (WIdx m j) := by sorry
