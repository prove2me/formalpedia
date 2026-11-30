-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KernelCount.cnt_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T12:40:58.87881+00:00
-- url     : https://prove2.me/submissions/b1381055-e3fb-476e-b9bb-707461e01a23

import Mathlib
import Definitions.hex_73.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelL2RowsColumns
import Definitions.hex_26.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CntBasicOfKerBasic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Pointwise
open PositivityTheory.Rg.BcB.E1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KernelCount
namespace GlobalTheory.CompanionTheory.KernelCount
theorem _root_.solution (X : Ctx) {Ω Ω' : Set X.G} (h : Ω ⊆ Ω') (x : X.G) :
    cnt X.Γ Ω x ≤ cnt X.Γ Ω' x :=
  ENNReal.tsum_le_tsum fun _ => Set.indicator_le_indicator_of_subset h (fun _ => zero_le) _
end GlobalTheory.CompanionTheory.KernelCount
