-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JDB.sizes_clause_fifteen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:50:35.498179+00:00
-- url     : https://prove2.me/submissions/44f56d86-618d-4fa4-8513-7b0dde6ef055

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_3e.hex_e4.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_xeta
import Theorems.hex_a8.hex_b5.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_xS
import Theorems.hex_ab.hex_f7.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_win
import Theorems.hex_35.hex_0c.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_be
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
namespace Formalism.MainNotions.GlobalTheoryTheory.JDB
theorem _root_.solution {D : D7} (L : SizeData₂ D) (S : SizesAt L) (hx : 3 ≤ L.sc.x) :
    ∀ ρ, (D.R.k : ℝ) * (4 * ((D.s.Del : ℚ) : ℝ)) ≤ StandardLattice.bN D ρ 0 / L.sc.x ∧
      wj D (D.R.m - 1 + 1) ρ ≤ 2 * L.sc.b := by
  intro ρ
  have hm := D.R.two_le_m
  have hx0 : 0 < L.sc.x := by linarith
  refine ⟨?_, (db_win L S hx ρ (D.R.m - 1) (by omega)).2⟩
  rw [← L.Sc_eq, le_div_iff₀ hx0]
  obtain ⟨a1, a2⟩ := db_win L S hx ρ 0 (by omega)
  obtain ⟨b1, b2⟩ := db_be L ρ 0 (by omega)
  have hxη := db_xeta L S hx
  have hxS := db_xS L S hx
  have hη := L.etaSz_pos
  nlinarith
end Formalism.MainNotions.GlobalTheoryTheory.JDB
