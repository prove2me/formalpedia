-- Prove2me | solution 1 for Formalism.L2.SG.DiamondFree.RamFunX.trl_mulSingle_mul_nmF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:11:48.545449+00:00
-- url     : https://prove2.me/submissions/4fbecfc7-50b2-4d19-b266-f4366ab659f5

import Mathlib
import Definitions.hex_b4.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_ClassAct
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_c0.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_DiamondFree
import Theorems.hex_8f.hex_93.Thm_Formalism_L2_Col_RamFun_trl_mul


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
theorem _root_.solution (i : ι) (g : G i) :
    trl K M (Pi.mulSingle i g) * nmF K M (G := G) i = nmF K M i := by
  unfold nmF
  rw [Finset.mul_sum]
  simp_rw [trl_mul, ← Pi.mulSingle_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => rfl)
end Formalism.L2.SG.DiamondFree.RamFunX
