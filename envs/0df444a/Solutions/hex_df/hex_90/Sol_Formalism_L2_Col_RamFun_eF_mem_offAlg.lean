-- Prove2me | solution 1 for Formalism.L2.Col.RamFun.eF_mem_offAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:49:02.039425+00:00
-- url     : https://prove2.me/submissions/deb71f94-f0a2-482e-b68e-dbc6d560a5d3

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Theorems.hex_72.hex_24.Thm_Formalism_L2_Col_RamFun_one_mem_offAlg
import Theorems.hex_84.hex_44.Thm_Formalism_L2_Col_RamFun_nmF_mem_offAlg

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
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type}
  [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)] {M : Type} [AddCommGroup M] [Module K M]
namespace Formalism.L2.Col.RamFun
theorem _root_.solution {i j : ι} (h : j ≠ i) : eF K G M j ∈ offAlg K G M i :=
  Submodule.sub_mem _ (one_mem_offAlg i) (Submodule.smul_mem _ _ (nmF_mem_offAlg h))
end Formalism.L2.Col.RamFun
