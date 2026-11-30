-- Prove2me | Theorems.hex_3d.hex_82.Thm_Formalism_L2_Pj_continuousOn_pnorm
-- name    : Formalism.L2.Pj.continuousOn_pnorm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:45:01.059018+00:00
-- url     : https://prove2.me/theorems/3d8258b7-a26e-51c0-bce7-0ed7654f3553
-- title:
--   Pj: continuous On pnorm
-- statement:
--   The Pj construction uses the continuous On pnorm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FnDefE.lean#L75-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FnDefE.lean#L75-L94

import Definitions.hex_34.hex_6c.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnDefC
import Definitions.hex_49.hex_76.Def_Formalism_LocalToGlobal_ProjectiveLattices_NrmTieDef
import Definitions.hex_cb.hex_7a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveOpen
import Definitions.hex_31.hex_45.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfB
import Definitions.hex_42.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfD
import Definitions.hex_ac.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CompactEntryBounds
import Definitions.hex_c3.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalFlagTranslateHolds
import Definitions.hex_62.hex_50.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnDefE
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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0 ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem Formalism.L2.Pj.continuousOn_pnorm (X : Data E r) (la : Wt X.Ψ r) {P : Frame X.Ψ r → ℂ} (hP : ContinuousOn P X.dom) :
    ContinuousOn (X.pnorm la P) X.dom := by sorry
