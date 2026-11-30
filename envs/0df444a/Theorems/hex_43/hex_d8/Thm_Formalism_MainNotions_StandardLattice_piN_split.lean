-- Prove2me | Theorems.hex_43.hex_d8.Thm_Formalism_MainNotions_StandardLattice_piN_split
-- name    : Formalism.MainNotions.StandardLattice.piN_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T07:50:20.347918+00:00
-- url     : https://prove2.me/theorems/43d8d308-3ba4-4f0f-a07d-ccae6ff7c2ba
-- title:
--   Standard Lattice: pi N split
-- statement:
--   The Standard Lattice construction uses the pi N split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LemmaFiveOneOfTheoremTwo.lean#L169-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LemmaFiveOneOfTheoremTwo.lean#L169-L173

import Definitions.hex_d7.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PartFiveExplicitOfPropositions
import Definitions.hex_c9.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaFiveOneOfTheoremTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset

theorem Formalism.MainNotions.StandardLattice.piN_split (k n g : ℕ) : piN (k + n) g = piN k g * ∏ j ∈ Ioc k (k + n), (1 - ((g : ℝ) ^ j)⁻¹) := by sorry
