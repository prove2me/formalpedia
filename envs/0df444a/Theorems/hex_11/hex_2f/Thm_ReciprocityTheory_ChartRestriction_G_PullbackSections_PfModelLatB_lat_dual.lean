-- Prove2me | Theorems.hex_11.hex_2f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatB_lat_dual
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatB.lat_dual
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:37:09.233383+00:00
-- url     : https://prove2.me/theorems/112f7870-edf9-5985-959f-5108f78291d0
-- title:
--   Pf Model Lat B: lat dual
-- statement:
--   The Pf Model Lat B construction uses the lat dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelLatB.lean#L105-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelLatB.lean#L105-L203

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

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatB.lat_dual (hP : FactPrincipalDatum) {D : D7} (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j)
    (σ : T.Q.c.F →+* ℂ) (hσ : GoodEmb T.Q.c σ) (k : (T.U j σ).Comp) (y : Fin D.R.r → D.host.E) :
    y ∈ ((T.U j σ).X k).Λ ↔
      ∀ z ∈ ((T.U j σ).X k).Λ, D.host.xi0 * herm ((T.U j σ).X k).Gm y z ∈ Dinv D := by sorry
