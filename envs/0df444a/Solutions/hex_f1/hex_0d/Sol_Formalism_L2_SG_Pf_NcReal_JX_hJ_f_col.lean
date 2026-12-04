-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.hJ_f_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:22:45.371069+00:00
-- url     : https://prove2.me/submissions/498412bb-bb0f-4028-b925-c5796430f5f0

import Mathlib
import Definitions.hex_00.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXPS
import Definitions.hex_fa.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MMatEntryMeasurable
import Definitions.hex_ae.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NChartP
import Definitions.hex_0e.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_KapEqParts
import Definitions.hex_d5.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXHU
import Definitions.hex_a5.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXLeb
import Theorems.hex_27.hex_e0.Thm_Formalism_L2_SG_Pf_WFL_Qi_mulVec_eI
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField Formalism.BasicNotions
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf
  Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut
variable {r k : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {e f : Fin r → Fin (2 * r + k + 1) → ℂ}
  {w : Fin k → Fin (2 * r + k + 1) → ℂ}
namespace Formalism.L2.SG.Pf.NcReal.JX
theorem _root_.solution {z0 : Fin (2 * r + k + 1) → ℂ} (g : Formalism.REAL.UJ ε) (b : Fin r) (j : Fin (2 * r + k + 1)) :
    hJ ε (f b) (uMat g *ᵥ colQ e f w z0 j) = (Qi ε e f w z0 * uMat g * Qm e f w z0) (eI k r b) j := by
  rw [(Qi_mulVec_eI (ε := ε) (e := e) (f := f) (wf := w) (z0 := z0) _ b).symm, Matrix.mulVec_mulVec]
  rfl
end Formalism.L2.SG.Pf.NcReal.JX
