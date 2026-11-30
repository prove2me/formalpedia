-- Prove2me | Theorems.hex_00.hex_85.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_sum_det
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_sum_det
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:05:39.982152+00:00
-- url     : https://prove2.me/theorems/00859229-0ad2-552e-bba5-f754e34afaff
-- title:
--   Local Lattice Bases: bw D sum det
-- statement:
--   The Local Lattice Bases construction uses the bw D sum det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwDecomp.lean#L84-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwDecomp.lean#L84-L94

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_sum_det {ι : Type} [DecidableEq ι] (s : Finset ι) (X : ι → Matrix (Fin r) (Fin r) ℂ)
    (h1 : ∀ i ∈ s, (1 + X i).det = 1) (h0 : ∀ i ∈ s, ∀ i' ∈ s, X i * X i' = 0) :
    (1 + ∑ i ∈ s, X i).det = 1 := by sorry
