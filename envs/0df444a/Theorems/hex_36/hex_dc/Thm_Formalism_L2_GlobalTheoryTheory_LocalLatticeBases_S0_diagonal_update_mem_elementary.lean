-- Prove2me | Theorems.hex_36.hex_dc.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_diagonal_update_mem_elementary
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.diagonal_update_mem_elementary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:59:33.809667+00:00
-- url     : https://prove2.me/theorems/36dc1e9b-1668-56b7-bd25-c493050de5c6
-- title:
--   S0: diagonal update mem elementary
-- statement:
--   The S0 construction uses the diagonal update mem elementary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/PowSmulLatticeLeWeightLatticeTop.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/PowSmulLatticeLeWeightLatticeTop.lean#L17-L29

import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_3c.hex_76.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SecondBranchInclLengthOfLengths
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_88.hex_3b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PowSmulLatticeLeWeightLatticeTop
import Theorems.hex_7c.hex_18.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_diagonal_update_mem_elementary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions NumberField
variable {O : Subring ℂ} {r : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.diagonal_update_mem_elementary (j : Fin r) {p : ℂ} (hp : p ∈ O) :
    Matrix.diagonal (Function.update (1 : Fin r → ℂ) j p) ∈ bwA_EO O r := by sorry
