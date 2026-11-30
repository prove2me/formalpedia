-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaETailLog_proof_94fe24983c2c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:45:38.100238+00:00
-- url     : https://prove2.me/submissions/8979f8cb-2b4b-450e-8148-eec9df8ee2d6

import Mathlib
import Definitions.hex_8e.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETailLog
import Definitions.hex_a6.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETailMass
import Definitions.hex_f8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StTailLogOfMass
import Definitions.hex_dd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaETailLog
import Theorems.hex_cb.hex_26.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_isOpen_secOpen_5361407c75f5
import Theorems.hex_cb.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuousOn_rSec_a27ba3e161e3
import Theorems.hex_af.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_exp_one_le_rSec_b1c044148f5f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection logNormSec)
variable {D : ℕ} {X : Type*} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace LemmaETailLog
theorem _root_.solution (h₁ : LemmaETailMass.Statement) (h₂ : TailLogOfMass.Statement) :
    LemmaETailLog.Statement := by
  intro X _ _ _ D A Om L s hL hs hd hle C₁ hC₁
  obtain ⟨CE, hCE⟩ := h₁ D A Om L s hL hs hd hle C₁ hC₁
  refine ⟨shellConst D * CE, fun u hu => ?_⟩
  exact h₂ D A (secOpen s) (rSec L s) Om.pot u (isOpen_secOpen hL hs) (continuousOn_rSec hL hs)
    (fun y _ => exp_one_le_rSec hle y) Om.isPot (fun i => (hu i).smooth) (fun i => (hu i).nonneg) CE
    (hCE u hu)
end LemmaETailLog
end GroundTheory.Heights₂.Heights.AnalyticLimit
