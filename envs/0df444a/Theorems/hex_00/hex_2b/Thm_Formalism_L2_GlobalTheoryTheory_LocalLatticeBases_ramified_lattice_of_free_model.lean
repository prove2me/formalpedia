-- Prove2me | Theorems.hex_00.hex_2b.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_ramified_lattice_of_free_model
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_lattice_of_free_model
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:27:49.70438+00:00
-- url     : https://prove2.me/theorems/002b8333-4302-5e6c-905d-fd115d2bb453
-- title:
--   Local Lattice Bases: ramified lattice of free model
-- statement:
--   The Local Lattice Bases construction uses the ramified lattice of free model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/RamifiedLatticePropsOfModel.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/RamifiedLatticePropsOfModel.lean#L49-L54

import Definitions.hex_dd.hex_c5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_EqOneOfCoprimeTorsionTwoPrimes
import Definitions.hex_17.hex_91.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedRankEqFinrank
import Definitions.hex_76.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ExistsIntegerSmulMemOfSpanTop
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Classical NumberField

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_lattice_of_free_model
    (h : ∀ (D : D7) (u : D.what₂.Word), FormsCompatible D u → HidaSetting D u → admS D u →
      Nonempty (FreeRankModel (D.mem u).A) ∧ 0 < D.duS u ∧ RamifiedSlopeFormula D u ∧ LatticeInclusionLength D u) : RamifiedLatticeFamily := by sorry
