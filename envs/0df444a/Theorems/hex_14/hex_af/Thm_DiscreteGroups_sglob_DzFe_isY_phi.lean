-- Prove2me | Theorems.hex_14.hex_af.Thm_DiscreteGroups_sglob_DzFe_isY_phi
-- name    : DiscreteGroups.sglob.DzFe.isY_phi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:03:12.090549+00:00
-- url     : https://prove2.me/theorems/14af2885-5c8b-55f2-8cb1-1464ca9a6a6a
-- title:
--   Dz Fe: is Y phi
-- statement:
--   The Dz Fe construction uses the is Y phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeDec.lean#L122-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeDec.lean#L122-L145

import Mathlib
import Definitions.hex_08.hex_a7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeMat
import Definitions.hex_d8.hex_e9.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeDec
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

theorem DiscreteGroups.sglob.DzFe.isY_phi {j : ℕ} (hj : j < m) (p : (SIdx m → ZMod g) × (ZMod g)ˣ × (WIdx m j → ZMod g)) :
    IsY j ((phi j p : Gn g (m + 1)) : Mt g (m + 1)) := by sorry
