-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.isEig_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:14:10.483051+00:00
-- url     : https://prove2.me/submissions/6fad68b1-f90d-4a2f-b8e8-6927fd57f67e

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_13.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSplit
import Definitions.hex_81.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_MultHasCompactSupport
import Definitions.hex_a3.hex_20.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PActLoc
import Theorems.hex_7f.hex_32.Thm_PositivityTheory_Rg_BcB_CG_gel_sum
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Topology
open GlobalTheory.CuspRep PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC.Bridge (along atW)
open scoped ContDiff Classical
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace PositivityTheory.Rg.BcB.CG
theorem _root_.solution {ι : Type} [Fintype ι] (χ : Inf n) (φ : ι → Mat n → ℂ) (b : ι → V)
    (hφ : ∀ j, ContDiffOn ℝ ∞ (φ j) (GLs n)) (he : ∀ j, IsEig χ (φ j)) : IsEig χ (fun x => ∑ j, φ j x • b j) := by
  intro s m g hg
  rw [gel_sum s m φ b hφ hg, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [he j s m g hg, smul_eq_mul, mul_smul]
end PositivityTheory.Rg.BcB.CG
