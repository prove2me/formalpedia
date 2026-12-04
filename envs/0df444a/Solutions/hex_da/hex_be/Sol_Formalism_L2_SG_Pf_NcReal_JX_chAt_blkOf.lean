-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.chAt_blkOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:58:39.376122+00:00
-- url     : https://prove2.me/submissions/fbb39bde-2a7c-43a1-8d1c-c3827129c43f

import Mathlib
import Definitions.hex_cc.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKS
import Definitions.hex_5f.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKL
import Theorems.hex_10.hex_be.Thm_Formalism_L2_SG_Pf_NcReal_JX_sclT_ne
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext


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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {ι : Type} {r k : ℕ}
namespace Formalism.L2.SG.Pf.NcReal.JX
theorem _root_.solution {T : ℝ} (hT : 0 < T) (M : ι → Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (v : ι) :
    chAt T (blkOf T M) v = (WlocSk.NB.psiC (M v), WlocSk.NB.psiR (M v)) := by
  refine Prod.ext (funext fun c => ?_) rfl
  rcases c with p | ⟨b, j⟩ | p
  · rfl
  · show sclT T j * WlocSk.NB.psiC (M v) (Sum.inr (Sum.inl (b, j))) / sclT T j = _
    rw [mul_div_cancel_left₀ _ (sclT_ne hT j)]
  · rfl
end Formalism.L2.SG.Pf.NcReal.JX
