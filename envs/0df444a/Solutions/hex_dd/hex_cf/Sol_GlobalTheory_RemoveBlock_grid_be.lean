-- Prove2me | solution 1 for GlobalTheory.RemoveBlock.grid_be
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:52:45.497006+00:00
-- url     : https://prove2.me/submissions/57b0c162-57a1-4e99-bffd-5679afc01f6e

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParameStatement
import Definitions.hex_c5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsRemoveBlockArrow
import Theorems.hex_3a.hex_d9.Thm_GlobalTheory_RemoveBlock_grid_b
import Theorems.hex_f9.hex_0e.Thm_GlobalTheory_RemoveBlock_grid_e
import Theorems.hex_d1.hex_47.Thm_Formalism_L2_Col_RowPar_gap_be


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.RemoveBlock
open GlobalTheory.SignedHC
variable (D : D7) (τ : D.what₂.Tau)
namespace GlobalTheory.RemoveBlock
theorem _root_.solution {l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ D.R.m) :
    ((D.R.t : ℚ) + 3) / 2 ≤ (grid D τ).e l - (grid D τ).b l := by
  rw [grid_e D τ h1 h2, grid_b D τ h1 h2]; exact (D.hc τ).gap_be _
end GlobalTheory.RemoveBlock
