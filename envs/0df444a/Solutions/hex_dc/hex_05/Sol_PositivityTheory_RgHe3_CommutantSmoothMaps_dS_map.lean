-- Prove2me | solution 1 for PositivityTheory.RgHe3.CommutantSmoothMaps.dS_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T14:31:51.969156+00:00
-- url     : https://prove2.me/submissions/c22536a1-90c1-422a-a995-f243ef8d5d72

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_7e.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothCore
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_ConjTransposeEqOfInG
import Definitions.hex_51.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_CommutantLemma_CommutantHolds
import Theorems.hex_46.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_dS
import Theorems.hex_fa.hex_ae.Thm_ReciprocityTheory_ChartRestriction_DS_exp_smul_mem_UJset
import Theorems.hex_f8.hex_5d.Thm_ReciprocityTheory_ChartRestriction_DS_hasDerivAt_dS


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
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3 PositivityTheory.RgHe3.CommutantSmoothMaps
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace PositivityTheory.RgHe3.CommutantSmoothMaps
theorem _root_.solution (hρ : IsURepOn (UJset ε) ρ) (T : H →L[ℂ] H) (hT : ∀ g ∈ UJset ε, Commute T (ρ g))
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) {v : H} (hv : IsSmoothVecU ε ρ v) :
    dS ρ X (T v) = T (dS ρ X v) := by
  have hf := hasDerivAt_dS hρ hX hv
  have hTf := (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hf
  have heq : (fun t : ℝ => ρ (NormedSpace.exp ((t : ℂ) • X)) (T v)) =
      ⇑(T.restrictScalars ℝ) ∘ fun t : ℝ => ρ (NormedSpace.exp ((t : ℂ) • X)) v := by
    funext t
    have hc := congrArg (fun S : H →L[ℂ] H => S v) (hT _ (exp_smul_mem_UJset hX t))
    exact hc.symm
  rw [show dS ρ X (T v) = deriv (fun t : ℝ => ρ (NormedSpace.exp ((t : ℂ) • X)) (T v)) 0 from rfl, heq]
  exact hTf.deriv
end PositivityTheory.RgHe3.CommutantSmoothMaps
