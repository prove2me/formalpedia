-- Prove2me | Theorems.hex_33.hex_ed.Thm_Formalism_L2_G_gatEF_of_tied
-- name    : Formalism.L2.G.gatEF_of_tied
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T05:44:20.285453+00:00
-- url     : https://prove2.me/theorems/33ed1bdc-f441-5698-9f2a-06025d338edd
-- title:
--   G: gat EF of tied
-- statement:
--   The G construction uses the gat EF of tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LinkGConcreteNoKer.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LinkGConcreteNoKer.lean#L20-L26

import Definitions.hex_43.hex_99.Def_Formalism_LocalToGlobal_GroupLattices_StdSubAtOfRing
import Definitions.hex_9b.hex_6f.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleFamilyNoKernel
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_4f.hex_ec.Def_Formalism_LocalToGlobal_GroupLattices_LinkGConcreteNoKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.G.gatEF_of_tied {eps : ℝ} (Fm : FamP eps) (h : GroupCompatibilityFamily Fm) : Ev Fm fun x i => TrivialStabiliserFiniteClasses (Fm.D x i) := by sorry
