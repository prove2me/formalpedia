-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.FPw.jet_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:09:08.527091+00:00
-- url     : https://prove2.me/submissions/e50d1bf1-679f-4eb2-9efe-3a1cf847cdc3

import Definitions.hex_98.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FourierProjections_PaIPZeroRight
import Definitions.hex_e9.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FourierProjections_IteratedFDerivTailZero
import Definitions.hex_d3.hex_97.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FourierProjections_ExpNEllMem
import Theorems.hex_6f.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_paU_split
import Theorems.hex_3f.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_S_mem
import Theorems.hex_c9.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_Pf_contDiff
import Theorems.hex_f2.hex_0d.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_T_contDiff
import Theorems.hex_5c.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_paD_tail_zero
import Theorems.hex_3b.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_paJet_add
import Theorems.hex_ce.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_paPoly_contDiff
import Theorems.hex_d8.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_I2_paS_deg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.I2.FPw
open MeasureTheory Complex Filter Topology
noncomputable section
variable {ι : Type} [Fintype ι]
open Classical
namespace ReciprocityTheory.ChartRestriction.G.I2.FPw
theorem _root_.solution {q c : ℕ} (a : EuclideanSpace ℂ ι) {F : EuclideanSpace ℂ ι → ℂ} (hF : F ∈ paPoly c) {N : ℕ}
    (hN : c ≤ N) : paJet c (paU q a F) = paJet c (fun v => expN N (ellL q a v) * Pf q a F v) := by
  have hs : paU q a F = (fun v => expN N (ellL q a v) * Pf q a F v) +
      (fun v => gN N (ellL q a v) * Pf q a F v) := by
    funext v; rw [paU_split q a F N v]; rfl
  rw [hs, paJet_add c (paPoly_contDiff (S_mem a hF N)) (T_contDiff a hF N)]
  have hT : paJet c (fun v => gN N (ellL q a v) * Pf q a F v) = 0 := by
    unfold paJet
    refine Finset.sum_eq_zero fun α hα => ?_
    rw [paD_tail_zero q a N (Pf_contDiff a hF) ((paS_deg hα).trans hN), zero_div, zero_smul]
  rw [hT, add_zero]
end ReciprocityTheory.ChartRestriction.G.I2.FPw
