-- Prove2me | Theorems.hex_00.hex_42.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_dataB_fam
-- name    : Formalism.MainNotions.GlobalTheoryTheory.JDB.dataB_fam
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:35:58.677302+00:00
-- url     : https://prove2.me/theorems/0042f7bb-ee8b-5321-b806-b97f97e55384
-- title:
--   JDB: data B fam
-- statement:
--   The JDB construction uses the data B fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1092-L1096
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1092-L1096

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JDB
open Formalism.FrobeniusOrbits

theorem Formalism.MainNotions.GlobalTheoryTheory.JDB.dataB_fam {eps : ℝ} (Fm : FamP eps) (x : ℝ) (h3 : 3 ≤ x) (hx : Fm.x1 < x) (i : Fm.Ix x) :
    StandardLattice.DataB (Fm.D x i) (Fm.L x i).sc (max 5 (Fm.CYL + 1)) (((Fm.D x i).s.Del : ℚ) : ℝ)
      (fun j ρ => wj (Fm.D x i) (j + 1) ρ) := by sorry
