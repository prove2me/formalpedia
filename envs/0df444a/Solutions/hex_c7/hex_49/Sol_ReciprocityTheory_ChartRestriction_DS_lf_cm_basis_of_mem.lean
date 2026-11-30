-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.lf_cm_basis_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:25:14.843062+00:00
-- url     : https://prove2.me/submissions/3b5959db-9e62-4e56-add1-7b72862e8e16

import Definitions.hex_b3.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeA
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockA
import Theorems.hex_2e.hex_65.Thm_ReciprocityTheory_ChartRestriction_DS_lf_cp_cm_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {x : Fin n × Fin n} {S : Finset (Fin (n * n))} (hx : finProdFinEquiv x ∈ S) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
      cmFock x.1 x.2 (fockBasis n S) = σ • fockBasis n (S.erase (finProdFinEquiv x)) ∧
      cpFock x.1 x.2 (fockBasis n (S.erase (finProdFinEquiv x))) = σ • fockBasis n S := by
  obtain ⟨σ, hσ, h1, h2⟩ := lf_cp_cm_basis (Finset.notMem_erase (finProdFinEquiv x) S)
  rw [Finset.insert_erase hx] at h1 h2
  exact ⟨σ, hσ, h2, h1⟩
end ReciprocityTheory.ChartRestriction.DS
