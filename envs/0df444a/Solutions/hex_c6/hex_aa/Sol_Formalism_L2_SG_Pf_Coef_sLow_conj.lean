-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Coef.sLow_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T20:45:35.791609+00:00
-- url     : https://prove2.me/submissions/ba48a245-92ba-4b7a-b667-289e2e30cf78

import Definitions.hex_28.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPhase
import Definitions.hex_58.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPh
import Definitions.hex_03.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOrb
import Definitions.hex_cc.hex_9c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPhaseL
import Theorems.hex_2c.hex_97.Thm_Formalism_L2_SG_Pf_LocOrbCut_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.LocOrbSumPf Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [CommRing K] {n : ℕ}
namespace Formalism.L2.SG.Pf.Coef
theorem _root_.solution (A : Matrix (Fin n) (Fin n) K) (d d' : Fin n → K) (c : K)
    (hc : ∀ (j : Fin n) (h : j.val + 1 < n), d ⟨j.val + 1, h⟩ * d' j = c) :
    Formalism.DoubleCosetMeasures.sLow (Matrix.diagonal d * A * Matrix.diagonal d') = c * Formalism.DoubleCosetMeasures.sLow A := by
  unfold Formalism.DoubleCosetMeasures.sLow
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [Matrix.mul_diagonal, Matrix.diagonal_mul, ← hc j h]
    ring
  · rw [mul_zero]
end Formalism.L2.SG.Pf.Coef
