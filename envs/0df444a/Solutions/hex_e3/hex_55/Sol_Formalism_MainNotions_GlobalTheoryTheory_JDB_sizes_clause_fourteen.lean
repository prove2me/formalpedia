-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JDB.sizes_clause_fourteen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:52:11.37218+00:00
-- url     : https://prove2.me/submissions/5c42b98a-e338-46e6-ba4e-ffdc58b707b8

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_2a.hex_4c.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_bN
import Theorems.hex_9c.hex_56.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_wj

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
theorem _root_.solution {D : D7} : ∀ (ρ : D.what₂.Tau) j, j + 1 < D.R.m → wj D (j + 1) ρ < StandardLattice.bN D ρ (j + 1) := by
  intro ρ j hj
  have hj0 : j < D.R.m := by omega
  rw [db_wj ρ j hj0, db_bN ρ (j + 1) hj]
  have h1 := (D.hc ρ).gap_eb ⟨j, hj0⟩ hj
  have h2 : (((((D.R.t : ℚ) + 3) / 2 : ℚ)) : ℝ) ≤
      (((D.hc ρ).b ⟨j + 1, hj⟩ - (D.hc ρ).e ⟨j, hj0⟩ : ℚ) : ℝ) := by exact_mod_cast h1
  push_cast at h2
  have ht : (0 : ℝ) ≤ D.R.t := Nat.cast_nonneg _
  linarith
end Formalism.MainNotions.GlobalTheoryTheory.JDB
