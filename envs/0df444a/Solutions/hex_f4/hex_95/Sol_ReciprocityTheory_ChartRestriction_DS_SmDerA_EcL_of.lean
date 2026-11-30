-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.SmDerA.EcL_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T14:21:00.140846+00:00
-- url     : https://prove2.me/submissions/1eaa4ea0-cdd5-4a28-b239-ad1611259198

import Definitions.hex_dd.hex_d1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothDS
import Definitions.hex_67.hex_2c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothBr
import Definitions.hex_cd.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothA
import Theorems.hex_af.hex_1d.Thm_ReciprocityTheory_ChartRestriction_DS_SmDerA_EcL_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.SmDerA
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace ReciprocityTheory.ChartRestriction.DS.SmDerA
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) {A B : Matrix (Fin n) (Fin n) ℂ} (hA : inG ε A) (hB : inG ε B) :
    EcL hσ (A + Complex.I • B) = Tm hσ A + Complex.I • Tm hσ B := by
  rw [EcL_apply, cpart1_of hA hB, cpart2_of hA hB]
end ReciprocityTheory.ChartRestriction.DS.SmDerA
