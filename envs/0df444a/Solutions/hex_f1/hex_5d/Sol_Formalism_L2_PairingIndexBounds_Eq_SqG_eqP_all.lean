-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.SqG.eqP_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:09:21.814624+00:00
-- url     : https://prove2.me/submissions/13a1a1e1-e5b5-45ab-bb5f-7e06681eda29

import Definitions.hex_80.hex_45.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SplitPairOfGen
import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Definitions.hex_52.hex_2b.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_EqPAll
import Theorems.hex_f8.hex_12.Thm_Formalism_L2_PairingIndexBounds_Eq_SqG_eqP_gen
import Theorems.hex_6d.hex_ae.Thm_Formalism_L2_PairingIndexBounds_Rec_discrNZ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.SqG
namespace Formalism.L2.PairingIndexBounds.Eq.SqG
theorem _root_.solution {D : Formalism.BasicNotions.D7} {cc : Ideal (NumberField.RingOfIntegers D.host.K)} {δ : ℂ}
    (B : Formalism.L2.Ker.Base D cc δ) (hcc : Formalism.MainNotions.TaylorLogMetric.IsCurveIdeal D cc) (hδ : Formalism.MainNotions.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ)
    (hS : B.StdOK) (χ : Formalism.MainNotions.TaylorLogMetric.IdE D → ℂ) (hχ : Formalism.MainNotions.TaylorLogMetric.IsChi D χ) (hP : SplitPairGen) : B.EqP χ := by
  have hδ0 : δ ≠ 0 := by
    intro h0
    apply Formalism.L2.PairingIndexBounds.Rec.discrNZ D cc hcc
    rw [← hδ, h0]
    norm_num
  exact eqP_gen B hcc hδ hδ0 hS χ hχ hP
end Formalism.L2.PairingIndexBounds.Eq.SqG
