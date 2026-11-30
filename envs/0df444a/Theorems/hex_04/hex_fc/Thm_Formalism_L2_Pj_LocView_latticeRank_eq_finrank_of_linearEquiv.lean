-- Prove2me | Theorems.hex_04.hex_fc.Thm_Formalism_L2_Pj_LocView_latticeRank_eq_finrank_of_linearEquiv
-- name    : Formalism.L2.Pj.LocView.latticeRank_eq_finrank_of_linearEquiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:40:32.656157+00:00
-- url     : https://prove2.me/theorems/04fc31b6-b5af-5a3a-8942-fc7974684663
-- title:
--   Loc View: lattice Rank eq finrank of linear Equiv
-- statement:
--   The Loc View construction uses the lattice Rank eq finrank of linear Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PhiSetPullSub.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PhiSetPullSub.lean#L69-L70

import Definitions.hex_48.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_ResChPrime
import Definitions.hex_89.hex_0a.Def_Formalism_LocalToGlobal_ProjectiveLattices_PhiSetPullSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.BasicNotions Formalism.MainNotions NumberField
open Formalism.L2.Pj.LocView
variable {D : D7} {r j p : ℕ} (L : ModuliIntegralCharts.Loc D r j p) {Z : L.Mdl} (y : L.Pt Z) {Y' : Type} [AddCommGroup Y']
  [Module (𝓞 D.host.E) Y']

theorem Formalism.L2.Pj.LocView.latticeRank_eq_finrank_of_linearEquiv (e : L.Ylat y ≃ₗ[𝓞 D.host.E] Y') : L.dP y = Module.finrank ℤ Y' := by sorry
