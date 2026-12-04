-- Prove2me | Theorems.hex_32.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_substitution_one
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.substitution_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:14:35.338629+00:00
-- url     : https://prove2.me/theorems/32b76fe8-3418-54ac-ba09-eeecfd7e62a8
-- title:
--   Local Lattice Bases: substitution one
-- statement:
--   The Local Lattice Bases construction uses the substitution one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocInd.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocInd.lean#L11-L19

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.substitution_one {ι : Type} {n : ℕ} (P : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    subP (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ)) P = P := by sorry
