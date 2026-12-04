-- Prove2me | solution 1 for Formalism.L2.KerInert.RepComb.embH_smulO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:24:59.407721+00:00
-- url     : https://prove2.me/submissions/4e6c92fe-aa90-4779-855b-476fec7312d6

import Definitions.hex_bb.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepComb
import Definitions.hex_35.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_2e.hex_4f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ExistsIntegralMulOrderElement
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_b1.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepComb
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepComb
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {a b : ℕ}
namespace Formalism.L2.KerInert.RepComb
theorem _root_.solution (δ : ℂ) (r : 𝓞 D.host.E) (x : Formalism.L2.Col.HomE D.host.E a b) :
    embH (ι := D.what₂.Tau) (fun τ => TaylorLogMetric.embT D τ) δ (r • x) =
      KS.opM (r : D.host.E) (embH (ι := D.what₂.Tau) (fun τ => TaylorLogMetric.embT D τ) δ x) := by
  funext τ i j
  show δ * TaylorLogMetric.embT D τ ((r • x) (Pi.single j 1) i) = TaylorLogMetric.embT D τ (r : D.host.E) * (δ * TaylorLogMetric.embT D τ (x (Pi.single j 1) i))
  rw [LinearMap.smul_apply, Pi.smul_apply, Algebra.smul_def, map_mul]
  show δ * (TaylorLogMetric.embT D τ (r : D.host.E) * _) = _
  ring
end Formalism.L2.KerInert.RepComb
