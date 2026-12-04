-- Prove2me | solution 1 for Formalism.L2.Col.gll_Nm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:31:31.24515+00:00
-- url     : https://prove2.me/submissions/1a91e8db-7562-4f3b-9410-49b10f459898

import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_fd.hex_55.Def_Formalism_LocalToGlobal_Columns_TiedGlLev
import Theorems.hex_70.hex_e4.Thm_Formalism_L2_Col_gll_N

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions (Ranks)
open Formalism.L2.Forms (InJ aOf skipOf fcOf)
namespace Formalism.L2.Col
theorem _root_.solution (R : Ranks) : R.N R.m = R.r + R.m * R.t + 1 := by
  rw [gll_N]; unfold Ranks.r; have := R.two_le_m; omega
end Formalism.L2.Col
