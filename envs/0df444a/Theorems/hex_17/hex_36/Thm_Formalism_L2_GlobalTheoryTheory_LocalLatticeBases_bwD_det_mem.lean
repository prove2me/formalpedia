-- Prove2me | Theorems.hex_17.hex_36.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_det_mem
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_det_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:01:05.140253+00:00
-- url     : https://prove2.me/theorems/1736ef48-16b5-52ca-b3a5-91f48c570e01
-- title:
--   Local Lattice Bases: bw D det mem
-- statement:
--   The Local Lattice Bases construction uses the bw D det mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwDecomp.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwDecomp.lean#L45-L49

import Definitions.hex_71.hex_bd.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfDecompGlob
import Definitions.hex_44.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField
variable (O : Subring ℂ)
variable {O} {r : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_det_mem {M : Matrix (Fin r) (Fin r) ℂ} (h : bwD_Int O M) : M.det ∈ O := by sorry
