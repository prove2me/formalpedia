-- Prove2me | Theorems.hex_2a.hex_81.Thm_DiscreteGroups_sglob_DzFe_rot_symm_val
-- name    : DiscreteGroups.sglob.DzFe.rot_symm_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:05:48.930791+00:00
-- url     : https://prove2.me/theorems/2a81b0c1-8de5-55ba-9f9e-2fe47c002078
-- title:
--   Dz Fe: rot symm val
-- statement:
--   The Dz Fe construction uses the rot symm val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeDec.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeDec.lean#L24-L28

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

theorem DiscreteGroups.sglob.DzFe.rot_symm_val (i : Fin (m + 1)) (hi : i ≠ 0) : (((finRotate (m + 1)).symm i : Fin (m + 1)) : ℕ) + 1 = i := by sorry
