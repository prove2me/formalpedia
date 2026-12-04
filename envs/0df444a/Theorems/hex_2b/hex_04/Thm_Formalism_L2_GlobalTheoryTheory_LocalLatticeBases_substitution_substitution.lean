-- Prove2me | Theorems.hex_2b.hex_04.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_substitution_substitution
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.substitution_substitution
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:14:37.21993+00:00
-- url     : https://prove2.me/theorems/2b040bfb-b1b4-5dfe-96e9-8286d59e5511
-- title:
--   Local Lattice Bases: substitution substitution
-- statement:
--   The Local Lattice Bases construction uses the substitution substitution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocInd.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocInd.lean#L21-L30

import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_34.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocElim
import Definitions.hex_63.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocInd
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField Classical
open scoped Matrix

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.substitution_substitution {ι : Type} {n : ℕ} (o o' : ι → Matrix (Fin n) (Fin n) ℂ) (P : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    subP o (subP o' P) = subP (fun τ => o' τ * o τ) P := by sorry
