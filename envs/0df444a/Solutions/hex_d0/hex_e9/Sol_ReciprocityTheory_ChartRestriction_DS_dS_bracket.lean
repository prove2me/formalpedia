-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.dS_bracket
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:31:20.413213+00:00
-- url     : https://prove2.me/submissions/c3123392-eea3-4809-96ca-84eb0fe52cff

import Definitions.hex_ef.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothDefs
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_67.hex_2c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothBr
import Theorems.hex_f5.hex_43.Thm_ReciprocityTheory_ChartRestriction_DS_smBr_inUJ_one
import Theorems.hex_da.hex_95.Thm_ReciprocityTheory_ChartRestriction_DS_smBr_rdBracket
import Theorems.hex_a8.hex_de.Thm_ReciprocityTheory_ChartRestriction_DS_smBr_loc
import Theorems.hex_f8.hex_8d.Thm_ReciprocityTheory_ChartRestriction_DS_smBr_dS_eq
import Theorems.hex_ed.hex_38.Thm_ReciprocityTheory_ChartRestriction_DS_smBr_orbit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix Filter Topology
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) (hY : inG ε Y)
    {v : H} (hv : IsSmoothVecU ε σ v) :
    dS σ X (dS σ Y v) - dS σ Y (dS σ X v) = dS σ (X * Y - Y * X) v := by
  have e1 : dS σ X (dS σ Y v) = S7.RdV X (S7.RdV Y (fun g => σ g v)) 1 := by
    rw [smBr_dS_eq]
    exact smBr_loc (fun g hg => smBr_orbit hσ hY hv hg) hX smBr_inUJ_one
  have e2 : dS σ Y (dS σ X v) = S7.RdV Y (S7.RdV X (fun g => σ g v)) 1 := by
    rw [smBr_dS_eq]
    exact smBr_loc (fun g hg => smBr_orbit hσ hX hv hg) hY smBr_inUJ_one
  rw [e1, e2, smBr_dS_eq]
  exact smBr_rdBracket _ X Y 1 hv hX hY smBr_inUJ_one
end ReciprocityTheory.ChartRestriction.DS
