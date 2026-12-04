-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.unitaryCongruence.cong_Kg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:42:34.638482+00:00
-- url     : https://prove2.me/submissions/2edb75fc-da7e-44e6-9b13-8f873cc12523

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
import Theorems.hex_c6.hex_34.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_Kg_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.unitaryCongruence
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable (I : AutInst) (g : ℕ) {r k : ℕ} (e0 f0 : Fin r → VA I) (z0 : VA I) (bw bwd : Fin k → VA I)
namespace PI.UnitaryDimensionFormula.unitaryCongruence
theorem _root_.solution {x : I.Gf} (hx : x ∈ I.Kg g) (he0 : ∀ a, e0 a ∈ I.Lf) (hz0 : z0 ∈ I.Lf)
    (hbw : ∀ i, bw i ∈ I.Lf) : K2cong I g e0 z0 bw x := by
  have h := Kg_sub I g hx
  unfold Formalism.L2.SG.HidaSetting.K2cong Formalism.L2.SG.HidaSetting.InMod
  exact ⟨fun a => Submodule.mem_sup_right (h _ (he0 a)), Submodule.mem_sup_right (h _ hz0),
    fun i => Submodule.mem_sup_right (h _ (hbw i))⟩
end PI.UnitaryDimensionFormula.unitaryCongruence
