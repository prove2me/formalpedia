-- Prove2me | solution 1 for GlobalTheory.JetFrameCompare.wordDeriv_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:56:56.546501+00:00
-- url     : https://prove2.me/submissions/e6fd803a-9d30-46f1-ba6e-5faca262c7be

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TaylorCoefficientForms
import Definitions.hex_d3.hex_1c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TensorCoordinateForms
import Definitions.hex_0c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumTaylorCoordinateSpaceEntire
import Definitions.hex_6f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfUnitCoord
import Theorems.hex_f5.hex_d4.Thm_GlobalTheory_JetFrameCompare_wordDeriv_eq_lineDerivList
import Theorems.hex_ad.hex_4a.Thm_GlobalTheory_SCV_analyticOnNhd_of_differentiable
import Theorems.hex_42.hex_f7.Thm_GlobalTheory_lineDerivList_perm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open scoped ComplexConjugate Real
noncomputable section
open GlobalTheory GlobalTheory.JetFrameCompare
open GlobalTheory.IndefiniteRowSideFullHecke Formalism.DimensionVariation
variable {E κ W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
namespace GlobalTheory.JetFrameCompare
theorem _root_.solution (v : κ → E) {F : E → ℂ} (hF : Differentiable ℂ F) {w w' : List κ}
    (h : w.Perm w') : TensorCoordinateForms.wordDeriv v w F = TensorCoordinateForms.wordDeriv v w' F := by
  funext z
  rw [wordDeriv_eq_lineDerivList v hF, wordDeriv_eq_lineDerivList v hF]
  exact lineDerivList_perm (SCV.analyticOnNhd_of_differentiable hF Set.univ z (Set.mem_univ z)) (h.map v)
end GlobalTheory.JetFrameCompare
