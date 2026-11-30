-- Prove2me | Theorems.hex_0a.hex_10.Thm_Formalism_L2_Pj_evalWD_fr
-- name    : Formalism.L2.Pj.evalWD_fr
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T14:58:49.244718+00:00
-- url     : https://prove2.me/theorems/0a10bc83-f68a-4861-aa27-4ec6dd42bc2a
-- title:
--   Pj: eval WD fr
-- statement:
--   The Pj construction uses the eval WD fr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/UnitIndepOfCharts.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/UnitIndepOfCharts.lean#L28-L30

import Definitions.hex_9f.hex_1a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameProofs
import Definitions.hex_bf.hex_e0.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartWD
import Definitions.hex_b6.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnitIndepOfCharts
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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}

theorem Formalism.L2.Pj.evalWD_fr (h : FrChartF Xo c) :
    EvalWD (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) := by sorry
