-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JDB.rowsA_of_dataB_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:08:02.207866+00:00
-- url     : https://prove2.me/submissions/729abeff-8c03-40b0-a533-5855fb6fff8b

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
import Theorems.hex_f8.hex_0c.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_rowsA_of_dataB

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
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (x : ℝ) (h3 : (44 : ℝ) ^ 4 ≤ x) (hx : Fm.x1 < x) (i : Fm.Ix x)
    (C0 Δ : ℝ) (w : ℕ → (Fm.D x i).what₂.Tau → ℝ) (hB : StandardLattice.DataB (Fm.D x i) (Fm.L x i).sc C0 Δ w) :
    StandardLattice.RowsA (Fm.D x i) (Fm.L x i).sc C0 Δ := by
  have hLx := Fm.L_x x i hx
  have h3' : (44 : ℝ) ^ 4 ≤ (Fm.L x i).sc.x := by rw [hLx]; exact h3
  exact rowsA_of_dataB (Fm.L x i) (Fm.params x hx i) (Fm.sizes x hx i) h3' C0 Δ w hB
end Formalism.MainNotions.GlobalTheoryTheory.JDB
