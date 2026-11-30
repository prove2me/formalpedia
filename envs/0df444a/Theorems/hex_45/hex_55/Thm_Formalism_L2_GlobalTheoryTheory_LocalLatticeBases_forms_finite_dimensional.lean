-- Prove2me | Theorems.hex_45.hex_55.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_forms_finite_dimensional
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.forms_finite_dimensional
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T17:22:55.154393+00:00
-- url     : https://prove2.me/theorems/45553a0e-e96f-5476-a2f7-d99f59ea3b55
-- title:
--   Local Lattice Bases: forms finite dimensional
-- statement:
--   The Local Lattice Bases construction uses the forms finite dimensional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiamondPreservesRationalFormZero.lean#L82-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiamondPreservesRationalFormZero.lean#L82-L85

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_21.hex_26.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondPreservesRationalFormZero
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Classical
variable (D : D7) (u : D.what₂.Word)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.forms_finite_dimensional (i : ℕ) : FiniteDimensional ℂ ((D.fm u).Fi i) := by sorry
