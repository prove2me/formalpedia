-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WuDec.WB_continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:53:32.451644+00:00
-- url     : https://prove2.me/submissions/98eff351-8d22-44b4-879a-1754e628ae6f

import Mathlib
import Definitions.hex_d8.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUniq
import Definitions.hex_3c.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_QuotRaw
import Definitions.hex_9b.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ProductDecompositionHolds
import Definitions.hex_09.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_HaarWN
import Definitions.hex_55.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFLStepsLocHNProps
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUniqGen
import Theorems.hex_f2.hex_cf.Thm_Formalism_L2_SG_Pf_WuDec_continuous_gam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.WFL Formalism.QuantumDeterminants
open scoped InnerProductSpace ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WuDec
open Classical
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
  {e f : Fin r → Fin (2 * r + k + 1) → ℂ} {wf : Fin k → Fin (2 * r + k + 1) → ℂ}
  {z0 : Fin (2 * r + k + 1) → ℂ} {P0 B0 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
namespace Formalism.L2.SG.Pf.WuDec
theorem _root_.solution {V : Type} [TopologicalSpace V] [Zero V] (hF : IsFrameJ ε e f wf z0) (hCP : CayPair ε P0 B0)
    {W : Formalism.REAL.UJ ε → V} (hW : Continuous W) : ContinuousOn (WB hF hCP W) (UH (Hpk k r)) := by
  rw [continuousOn_iff_continuous_restrict]
  have hr : ∀ p : UH (Hpk k r), WB hF hCP W p.1 = W (gam hF hCP p.1 p.2) := by
    intro p
    unfold WB
    rw [dif_pos p.2]
  have hc : Continuous (fun p : UH (Hpk k r) => WB hF hCP W p.1) := by
    have hf : (fun p : UH (Hpk k r) => WB hF hCP W p.1) = fun p => W (gam hF hCP p.1 p.2) := funext hr
    rw [hf]
    exact hW.comp (continuous_gam hF hCP)
  exact hc
end Formalism.L2.SG.Pf.WuDec
