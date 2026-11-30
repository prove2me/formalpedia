-- Prove2me | solution 1 for Formalism.L2.Th1.GD.JL.linSub_inBlock
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:14:43.557278+00:00
-- url     : https://prove2.me/submissions/872045e1-7da5-4f73-98de-03d8f67b87e1

import Definitions.hex_83.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementA
import Definitions.hex_e7.hex_5e.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_CurveJetsUnramifiedHolds
import Definitions.hex_ce.hex_a8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_JetsLin
import Theorems.hex_13.hex_ac.Thm_Formalism_L2_Th1_GD_JL_hasSubst_block
import Theorems.hex_6f.hex_1c.Thm_Formalism_L2_Th1_GD_JL_four_form
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_e1.hex_82.Thm_Formalism_L2_Th1_G_TwoKernelNormBounds_hasSubst_lin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.C
open Formalism.L2.Th1.G
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.Th1.GD.JL
variable {K : Type} [Field K]
namespace Formalism.L2.Th1.GD.JL
theorem _root_.solution {n ν : Type} [Fintype n] [Fintype ν] (M : n → ν → K) (k : Fin 4)
    (T : MvPowerSeries n K) : linSub (four M) (inBlock k T) = inBlock k (linSub M T) := by
  unfold linSub inBlock
  rw [MvPowerSeries.subst_comp_subst_apply (hasSubst_block k) (hasSubst_lin (four M)),
    MvPowerSeries.subst_comp_subst_apply (hasSubst_lin M) (hasSubst_block k)]
  congr 1
  funext i
  rw [MvPowerSeries.subst_X (hasSubst_lin (four M)), four_form,
    ← MvPowerSeries.coe_substAlgHom (hasSubst_block k), map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_C,
    MvPowerSeries.subst_X (hasSubst_block k)]
end Formalism.L2.Th1.GD.JL
