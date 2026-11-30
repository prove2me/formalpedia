-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_covolume_leading_eq_gramCovol_firstBlock_3be2726a4c84
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:43:52.657748+00:00
-- url     : https://prove2.me/submissions/84e50c06-35b8-43ba-9e99-9a2e76907ce2

import Mathlib
import Definitions.hex_91.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_Statements
import Definitions.hex_58.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_IsOpenKappaOpenNeighbourhood
import Definitions.hex_92.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_CovolumeLeadingEqGramCovolFirstBlock
import Theorems.hex_29.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_covolume_eq_gramCovol_32a58a26729f
import Theorems.hex_c1.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_linearIndependent_leading_c863761b7f30

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart
open Matrix
noncomputable section
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart
theorem _root_.solution {g r : ℕ} (Y : Matrix (Fin g) (Fin g) ℝ)
    (hr : r ≤ g) :
    GroundTheory.Heights₂.Heights.covolume Y (fun j : Fin r => Pi.single (Fin.castLE hr j) (1 : ℂ)) =
      gramCovol Y (firstBlock hr) :=
  covolume_eq_gramCovol Y _ (linearIndependent_leading hr)
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart
