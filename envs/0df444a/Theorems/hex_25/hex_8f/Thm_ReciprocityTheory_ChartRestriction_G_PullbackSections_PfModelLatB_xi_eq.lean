-- Prove2me | Theorems.hex_25.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatB_xi_eq
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatB.xi_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:07:08.003797+00:00
-- url     : https://prove2.me/theorems/258f5580-d398-5182-a422-1176926db325
-- title:
--   Pf Model Lat B: xi eq
-- statement:
--   The Pf Model Lat B construction uses the xi eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelLatB.lean#L30-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelLatB.lean#L30-L62

import Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_d2.hex_48.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatB
open NumberField Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA FractionalIdeal
variable {r : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatB.xi_eq (hP : FactPrincipalDatum) (D : D7) (X : Data D.host.E r)
    (hX : ∀ τ : D.host.E →+* ℂ, ‖τ X.ξ0‖ = xiR D) : X.ξ0 = D.host.xi0 ∨ X.ξ0 = -D.host.xi0 := by sorry
