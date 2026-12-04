-- Prove2me | solution 1 for Formalism.L2.Col.RamFun.trl_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:39:12.38928+00:00
-- url     : https://prove2.me/submissions/a0789d06-d1a6-40f2-81e6-85e97046a00a

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Theorems.hex_8f.hex_93.Thm_Formalism_L2_Col_RamFun_trl_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.RamFun
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ i, CommGroup (G i)]
  [∀ i, Fintype (G i)] {M : Type} [AddCommGroup M] [Module K M]
namespace Formalism.L2.Col.RamFun
theorem _root_.solution (b b' : ∀ i, G i) : Commute (trl K M b) (trl K M b') := by
  show trl K M b * trl K M b' = trl K M b' * trl K M b
  rw [trl_mul, trl_mul, mul_comm]
end Formalism.L2.Col.RamFun
