-- Prove2me | Theorems.hex_39.hex_05.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_Int_mul
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_Int_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:22:35.849065+00:00
-- url     : https://prove2.me/theorems/39059d85-cc55-5ebd-b863-497ca84ac515
-- title:
--   Local Lattice Bases: bw D Int mul
-- statement:
--   The Local Lattice Bases construction uses the bw D Int mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwDecomp.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwDecomp.lean#L33-L34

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_Int_mul {A B : Matrix (Fin r) (Fin r) ℂ} (hA : bwD_Int O A) (hB : bwD_Int O B) : bwD_Int O (A * B) := by sorry
