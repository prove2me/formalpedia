-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.final_lowKMultOneG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:56:16.441185+00:00
-- url     : https://prove2.me/submissions/503404c9-d27c-4a2a-b3b1-75f3c238dcbf

import Definitions.hex_64.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EquivSigLamOfIsDS
import Definitions.hex_4b.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_AllSmoothOfKType
import Definitions.hex_2e.hex_bf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FinalA
import Definitions.hex_ed.hex_05.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FinalExists
import Definitions.hex_a4.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DiscreteSeriesUniqueLargeGap
import Theorems.hex_37.hex_5d.Thm_ReciprocityTheory_ChartRestriction_DS_casOnSmooth_of_isDS
import Theorems.hex_c2.hex_7f.Thm_ReciprocityTheory_ChartRestriction_DS_lowKMultOneG_of_cas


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
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution :
    ∀ (N : ℕ) (ε : Fin N → Bool) (lam : Fin N → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (σ : Matrix (Fin N) (Fin N) ℂ → (H →L[ℂ] H)), Formalism.QuantumDeterminants.IsHCParam lam → Formalism.MainNotions.S.IsDS ε lam σ →
      ∀ h : ℝ, Formalism.QuantumDeterminants.GapAtLeast ε lam h → (N : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ) + 1 < h →
      ∀ S S' : Submodule ℂ H, Formalism.MainNotions.S.IsKTypeOf ε σ (Formalism.QuantumDeterminants.lowK ε lam) S →
        Formalism.MainNotions.S.IsKTypeOf ε σ (Formalism.QuantumDeterminants.lowK ε lam) S' → S = S' := by
  intro N ε lam H _ _ σ hHC hDS h hgap hlt S S' hS hS'
  haveI : CompleteSpace H := hDS.1
  exact lowKMultOneG_of_cas N ε lam H σ hHC hDS h hgap hlt
    (casOnSmooth_of_isDS hDS ⟨hHC.1, h, hgap, hlt⟩) S S' hS hS'
end ReciprocityTheory.ChartRestriction.DS
