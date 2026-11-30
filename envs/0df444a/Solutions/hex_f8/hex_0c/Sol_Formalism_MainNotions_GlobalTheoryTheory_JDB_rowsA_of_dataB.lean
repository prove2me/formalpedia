-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JDB.rowsA_of_dataB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:54:41.571188+00:00
-- url     : https://prove2.me/submissions/008eaf0c-f77a-4426-98c2-3897b2513357

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
import Theorems.hex_8a.hex_ff.Thm_P2M_Formalism_MainNotions_GlobalTheoryTheory_JDB_rowsA_of__88c96b6da137
import Theorems.hex_f0.hex_05.Thm_Formalism_BasicNotions_Ranks_k_ge
import Theorems.hex_74.hex_0f.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_cloud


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
theorem _root_.solution {D : D7} (L : SizeData₂ D) (P : ParameterChoice' D L) (S : SizesAt L) (hx : (44 : ℝ) ^ 4 ≤ L.sc.x)
    (C0 Δ : ℝ) (w : ℕ → D.what₂.Tau → ℝ) (hB : StandardLattice.DataB D L.sc C0 Δ w) : StandardLattice.RowsA D L.sc C0 Δ := by
  obtain ⟨-, -, -, -, -, h6, -, -, h9, -⟩ := hB
  obtain ⟨c8, c9, c10, c12⟩ := db_cloud L P
  have hk := D.R.k_ge
  obtain ⟨ρ⟩ : Nonempty D.what₂.Tau := ⟨D.eTau.symm (Classical.arbitrary _)⟩
  have e1 := h9 ρ 0 (by omega)
  have e2 := c9 ρ 0 (by omega)
  have hΔ : Δ = ((D.s.Del : ℚ) : ℝ) := by linarith
  rw [hΔ]
  exact rowsA_of' L P S hx C0 fun i => (h6 i).2
end Formalism.MainNotions.GlobalTheoryTheory.JDB
