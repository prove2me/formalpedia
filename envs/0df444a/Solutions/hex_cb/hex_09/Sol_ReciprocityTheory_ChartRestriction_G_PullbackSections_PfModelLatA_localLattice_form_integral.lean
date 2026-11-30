-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA.localLattice_form_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:06:11.814311+00:00
-- url     : https://prove2.me/submissions/cf9ba27c-58cd-43a0-bb02-8f0f14cf90bf

import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
import Theorems.hex_15.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_cc_eq_conj
import Theorems.hex_22.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_cc_cc
import Theorems.hex_2e.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_herm_smul_left
import Theorems.hex_92.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_herm_smul_right
import Theorems.hex_1e.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_int_of_xi
import Theorems.hex_02.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_mem_latP
import Theorems.hex_ea.hex_07.Thm_Formalism_L2_Pj_conj_mem_AA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
open NumberField Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD FractionalIdeal
variable {r : ℕ}
variable (hP : FactPrincipalDatum) {D : D7} (G : Matrix (Fin r) (Fin r) D.host.E)
  (Λ : Submodule (𝓞 D.host.E) (Fin r → D.host.E))
  (hF : ∀ y, y ∈ Λ ↔ ∀ z ∈ Λ, D.host.xi0 * herm G y z ∈ Dinv D)
include hP hF
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
theorem _root_.solution {x y : Fin r → D.host.E} (hx : x ∈ lattice₂ D Λ) (hy : y ∈ lattice₂ D Λ) :
    IsIntegral ℤ (herm G x y) := by
  apply int_of_xi hP D
  intro a ha j hj
  have hj' : cc j ∈ D.host.AA := by rw [cc_eq_conj]; exact conj_mem_AA D hj
  have h1 := (hF (a • x)).1 (mem_latP.1 hx a ha) (cc j • y) (mem_latP.1 hy _ hj')
  rw [herm_smul_left, herm_smul_right, cc_cc] at h1
  exact h1
end ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
