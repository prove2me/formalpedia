-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DualCusp.height_invT_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:07:55.921766+00:00
-- url     : https://prove2.me/submissions/c746206d-0666-4ece-90a1-32a068993891

import Mathlib
import Definitions.hex_b9.hex_1b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_IsCuspFormDualMap
import Definitions.hex_3a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothConjugateInverseMem
import Definitions.hex_2e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartStarInvT
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_9c.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFormConjugateInverse
import Theorems.hex_92.hex_e9.Thm_GlobalTheory_CompanionTheory_DualCusp_norm_toL_transpose_le
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec
open PositivityTheory.PRW.GKD GlobalTheory.SmGL GlobalTheory.ThetaPull
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualCusp
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
omit [IsTotallyComplex E]
namespace GlobalTheory.CompanionTheory.DualCusp
theorem _root_.solution (y : GL (Fin a) (Cinf E)) : height (invT a (Cinf E) y) ≤ height y := by
  have h1 : ‖toL (invT a (Cinf E) y).val‖ ≤ ‖toL (y⁻¹).val‖ := norm_toL_transpose_le (y⁻¹).val
  have h2 : ‖toL ((invT a (Cinf E) y)⁻¹).val‖ ≤ ‖toL y.val‖ := norm_toL_transpose_le y.val
  unfold height
  linarith
end GlobalTheory.CompanionTheory.DualCusp
