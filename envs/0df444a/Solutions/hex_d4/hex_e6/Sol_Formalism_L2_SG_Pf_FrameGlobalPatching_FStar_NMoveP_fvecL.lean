-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.NMoveP.fvecL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:21:39.094032+00:00
-- url     : https://prove2.me/submissions/ef494abc-a92b-4e4d-b5ca-d80ad750f634

import Mathlib
import Definitions.hex_0a.hex_c9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarFwd
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_c1.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_XLeOrthXplus
import Definitions.hex_8a.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarNMove
import Theorems.hex_08.hex_44.Thm_PI_ScalarPairDr_W_fvec_last
import Theorems.hex_a3.hex_a5.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_fvec_last


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.NMoveP
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)
variable {S} {r : ℕ}
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.NMoveP
theorem _root_.solution {T : E} (F : FlagG S r T) : F.fvec (Fin.last r) = F.z :=
  PI.UnitaryGroupMassFormula.BetaLUniq.GN.fvec_last F
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.NMoveP
