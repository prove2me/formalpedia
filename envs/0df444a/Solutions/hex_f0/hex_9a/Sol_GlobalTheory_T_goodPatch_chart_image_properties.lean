-- Prove2me | solution 1 for GlobalTheory.T.goodPatch_chart_image_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:45:47.659817+00:00
-- url     : https://prove2.me/submissions/803fc985-f967-4ade-91c8-9dbdcd02168d

import Mathlib
import Definitions.hex_67.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodPatchChartImageProperties
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_75.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodPatchChartImagePropertiesStatement
import Theorems.hex_21.hex_83.Thm_GlobalTheory_GoodTop_goodPatch_image


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] {σ : F →+* ℂ} {X : Var F} {m : ℕ} (E : Fr (ratOf X) (fun _ : Unit => m) 0) (O : X.X.Opens) (H : Mat (fun _ : Unit => m) X.Fn → CxPts X.str σ → Mat (fun _ : Unit => m) ℂ) {e : OpenPartialHomeomorph (CxPts X.str σ) (V X.dim)} {S : Finset (Fin X.dim)} {A : Mat (fun _ : Unit => m) X.Fn} {W : Set (CxPts X.str σ)} {c : ℝ}, GoodPatch E O H e S A W c → IsOpen (e '' W) ∧ e '' (ptsIn X.str σ O ∩ W) = offHyp S (e '' W) ∧ ∀ K : Set (CxPts X.str σ), IsClosed K → K ⊆ W → IsCompact (e '' K) := by
  first | exact @GlobalTheory.GoodTop.goodPatch_image | exact GlobalTheory.GoodTop.goodPatch_image | (intros; apply GlobalTheory.GoodTop.goodPatch_image <;> assumption)
end _root_.GlobalTheory.T
