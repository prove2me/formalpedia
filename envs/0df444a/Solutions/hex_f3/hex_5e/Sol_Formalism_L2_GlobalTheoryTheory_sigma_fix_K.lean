-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.sigma_fix_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:31:06.554522+00:00
-- url     : https://prove2.me/submissions/3259f70a-6304-4fd1-9212-b2af3ce34f6f

import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_6b.hex_56.Def_Formalism_LocalToGlobal_HermitianColumns_ClsNonempty
import Definitions.hex_01.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfFlags
import Theorems.hex_45.hex_b3.Thm_Formalism_FrobeniusOrbits_galE_mem_Psi_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_a1.hex_ce.Thm_Formalism_HC_HostAx_galE_mem_Psi_iff
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.FrobeniusOrbits NumberField
namespace Formalism.L2.GlobalTheoryTheory
theorem _root_.solution {R : Ranks} (H : Host R) (g : R.Psi) {x : H.E} (hx : x ∈ H.K) :
    H.sigmaOf (g : R.GG) x = x := by
  have hg : H.galE (H.sigmaOf (g : R.GG)) = g :=
    (H.gal).apply_symm_apply _
  have hb : H.sigmaOf (g : R.GG) (H.sqd) = H.sqd :=
    (H.toHostAx.galE_mem_Psi_iff _).1 (by rw [hg]; exact g.2)
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy => rw [Set.mem_singleton_iff.1 hy]; exact hb
  | algebraMap r => exact AlgEquiv.commutes _ r
  | add y z _ _ hy hz => rw [map_add, hy, hz]
  | inv y _ hy => rw [map_inv₀, hy]
  | mul y z _ _ hy hz => rw [map_mul, hy, hz]
end Formalism.L2.GlobalTheoryTheory
