-- Prove2me | Theorems.hex_07.hex_9f.Thm_Formalism_G0_TopsChoiceProbabilityLemmas_cell_disjoint
-- name    : Formalism.G0.TopsChoiceProbabilityLemmas.cell_disjoint
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:10:47.546801+00:00
-- url     : https://prove2.me/theorems/079fcdbf-045b-43d9-be37-ae92dfff7894
-- title:
--   Tops Choice Probability Lemmas: cell disjoint
-- statement:
--   The Tops Choice Probability Lemmas construction uses the cell disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SubspaceCounting/SubspaceCountingProofs/ChoiceOfTopsRefined.lean#L247-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SubspaceCounting/SubspaceCountingProofs/ChoiceOfTopsRefined.lean#L247-L258

import Definitions.hex_a3.hex_53.Def_Formalism_SubspaceCounting_GoodOrbitIntervalTileCondition
import Definitions.hex_cb.hex_f5.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_TopsChoicePartA
import Definitions.hex_83.hex_8f.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_ChoiceOfTopsRefined
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.G0
open Formalism.G0.TopsChoiceProbabilityLemmas
open TopsConditionalProbabilityWindows

theorem Formalism.G0.TopsChoiceProbabilityLemmas.cell_disjoint {r u s c c' : ℕ} (hc : 1 ≤ c) (hc' : 1 ≤ c') (h : c ≠ c') :
    Disjoint (cell r u s c) (cell r u s c') := by sorry
