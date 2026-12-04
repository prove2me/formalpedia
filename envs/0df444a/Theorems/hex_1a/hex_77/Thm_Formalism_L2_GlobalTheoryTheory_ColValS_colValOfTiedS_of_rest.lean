-- Prove2me | Theorems.hex_1a.hex_77.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_colValOfTiedS_of_rest
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.colValOfTiedS_of_rest
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:17:58.477575+00:00
-- url     : https://prove2.me/theorems/1a7777bc-eb8d-50bd-bc0f-433e05ba9bbd
-- title:
--   Col Val S: col Val Of Tied S of rest
-- statement:
--   The Col Val S construction uses the col Val Of Tied S of rest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ClassesLevelZeroNonempty.lean#L68-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ClassesLevelZeroNonempty.lean#L68-L74

import Definitions.hex_93.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_ColValS
import Definitions.hex_a0.hex_0e.Def_Formalism_LocalToGlobal_GlobalTheory_LevelZeroClassLatticeIntegral
import Definitions.hex_74.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_BothSym
import Definitions.hex_e3.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_ClassesLevelZeroNonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.UG Formalism.UG.CS Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Herm Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Comp
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.ColValS.colValOfTiedS_of_rest
    (h : ∀ D : D7, Formalism.L2.Forms.ColsTiedSym D → flipTwoThree.adm3 D →
      ∀ u : D.what₂.Word, ∃ B : Formalism.MainNotions.GlobalTheoryTheory.Inhab.ColBase D u, ColRest B) :
    Formalism.MainNotions.RT.ColumnValuationFromTwistCompatibility := by sorry
