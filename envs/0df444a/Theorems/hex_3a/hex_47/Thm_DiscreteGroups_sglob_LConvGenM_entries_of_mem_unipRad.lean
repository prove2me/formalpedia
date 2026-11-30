-- Prove2me | Theorems.hex_3a.hex_47.Thm_DiscreteGroups_sglob_LConvGenM_entries_of_mem_unipRad
-- name    : DiscreteGroups.sglob.LConvGenM.entries_of_mem_unipRad
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:53:40.137131+00:00
-- url     : https://prove2.me/theorems/3a4782bf-4e36-5c3c-9307-24be91ad0e56
-- title:
--   LConv Gen M: entries of mem unip Rad
-- statement:
--   The LConv Gen M construction uses the entries of mem unip Rad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/EntriesOfMemUnipRad.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/EntriesOfMemUnipRad.lean#L18-L27

import Definitions.hex_48.hex_47.Def_Development_DiscreteGroups_GlobalIrreducibility_GoodColUInv
import Definitions.hex_de.hex_32.Def_Development_DiscreteGroups_GlobalIrreducibility_EntriesOfMemUnipRad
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
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.Whittaker Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvGenM
variable {k : Type} [Field k] {n : ℕ}

theorem DiscreteGroups.sglob.LConvGenM.entries_of_mem_unipRad (j : ℕ) (h : ∑ i, ![j, n - j] i = n) {g : GL (Fin n) k}
    (hg : g ∈ unipRad k (stdBlocks ![j, n - j] h)) (i l : Fin n) (hil : ¬ (i.val < j ∧ j ≤ l.val)) :
    (g : Matrix (Fin n) (Fin n) k) i l = (1 : Matrix (Fin n) (Fin n) k) i l := by sorry
