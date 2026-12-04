-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.SqG.eqP_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:45:56.799704+00:00
-- url     : https://prove2.me/submissions/048d9c3c-79cc-4179-b648-e2a251d81ccc

import Definitions.hex_75.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_EqPOfPair
import Definitions.hex_fb.hex_c2.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SplitPairGen
import Definitions.hex_80.hex_45.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SplitPairOfGen
import Theorems.hex_c0.hex_2d.Thm_Formalism_L2_PairingIndexBounds_Eq_SqG_splitPair_of_gen
import Theorems.hex_29.hex_25.Thm_Formalism_L2_PairingIndexBounds_Eq_SquareSplitPairs_eqP_of_pair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.SqG
namespace Formalism.L2.PairingIndexBounds.Eq.SqG
theorem _root_.solution {D : Formalism.BasicNotions.D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Formalism.L2.Ker.Base D cc δ)
    (hcc : Formalism.MainNotions.TaylorLogMetric.IsCurveIdeal D cc) (hδ : Formalism.MainNotions.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (hδ0 : δ ≠ 0) (hS : B.StdOK)
    (χ : Formalism.MainNotions.TaylorLogMetric.IdE D → ℂ) (hχ : Formalism.MainNotions.TaylorLogMetric.IsChi D χ) (hG : SplitPairGen) : B.EqP χ :=
  SquareSplitPairs.eqP_of_pair B hcc hδ hδ0 hS χ hχ (splitPair_of_gen hG D)
end Formalism.L2.PairingIndexBounds.Eq.SqG
