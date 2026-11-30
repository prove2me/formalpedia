-- Prove2me | solution 1 for P2M_GlobalTheory_HolDS_toBlocks___mul_fd46e17d7d40
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:42:16.068647+00:00
-- url     : https://prove2.me/submissions/88933b43-5a39-4379-bf28-d81900ae54d5

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_ae.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BlockOrderedSquareIntegrable
import Definitions.hex_e4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InstSecondCountable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Matrix MeasureTheory
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.HolDS
variable {p q : ℕ}
namespace GlobalTheory.HolDS
theorem _root_.solution (g x : Mat p q) :
    (g * x).toBlocks₁₂ = g.toBlocks₁₁ * x.toBlocks₁₂ + g.toBlocks₁₂ * x.toBlocks₂₂ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks g, ← Matrix.fromBlocks_toBlocks x, Matrix.fromBlocks_multiply]
  rfl
end GlobalTheory.HolDS
