-- Prove2me | Theorems.hex_1d.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_smul_mem_latP
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA.smul_mem_latP
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:31:48.896756+00:00
-- url     : https://prove2.me/theorems/1d9d4fea-3428-479e-8520-163a9f159073
-- title:
--   Pf Model Lat A: smul mem lat P
-- statement:
--   The Pf Model Lat A construction uses the smul mem lat P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelLatA.lean#L167-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelLatA.lean#L167-L172

import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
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

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA.smul_mem_latP (hP : FactPrincipalDatum) {D : D7} {Λ : Submodule (𝓞 D.host.E) (Fin r → D.host.E)}
    {b : D.host.E} (hb : b ∈ D.host.AA⁻¹) {z : Fin r → D.host.E} (hz : z ∈ Λ) : b • z ∈ lattice₂ D Λ := by sorry
