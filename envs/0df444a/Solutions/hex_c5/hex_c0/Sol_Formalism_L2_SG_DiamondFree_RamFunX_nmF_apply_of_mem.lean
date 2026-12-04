-- Prove2me | solution 1 for Formalism.L2.SG.DiamondFree.RamFunX.nmF_apply_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:12:34.779462+00:00
-- url     : https://prove2.me/submissions/0536f0a0-b984-4ba1-a842-497af7a1b92d

import Mathlib
import Definitions.hex_b4.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_ClassAct
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_c0.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_DiamondFree
import Theorems.hex_f7.hex_c1.Thm_Formalism_L2_SG_DiamondFree_RamFunX_mem_fixF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.DiamondFree
open Formalism.L2.Col Formalism.BasicNotions Formalism.HermitianLatticesTheory
open Formalism.L2.SG.DiamondFree.RamFunX
open Formalism.L2.Col.RamFun
variable (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (G : ι → Type) [∀ i, CommGroup (G i)]
  [∀ i, Fintype (G i)] (M : Type) [AddCommGroup M] [Module K M]
namespace Formalism.L2.SG.DiamondFree.RamFunX
theorem _root_.solution (i : ι) {F : (∀ i, G i) → M} (hF : F ∈ fixF K G M i) :
    nmF K M (G := G) i F = (Fintype.card (G i)) • F := by
  unfold nmF
  rw [LinearMap.sum_apply]
  simp_rw [(mem_fixF K G M i F).1 hF]
  rw [Finset.sum_const, Finset.card_univ]
end Formalism.L2.SG.DiamondFree.RamFunX
