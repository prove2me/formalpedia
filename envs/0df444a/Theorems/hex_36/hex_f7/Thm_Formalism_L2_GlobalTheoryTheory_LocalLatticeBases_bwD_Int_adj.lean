-- Prove2me | Theorems.hex_36.hex_f7.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_Int_adj
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_Int_adj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:01:04.760416+00:00
-- url     : https://prove2.me/theorems/36f72e9c-7c3f-5964-b51b-77151a966e54
-- title:
--   Local Lattice Bases: bw D Int adj
-- statement:
--   The Local Lattice Bases construction uses the bw D Int adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwDecomp.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwDecomp.lean#L51-L56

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_Int_adj {M : Matrix (Fin r) (Fin r) ℂ} (h : bwD_Int O M) : bwD_Int O M.adjugate := by sorry
