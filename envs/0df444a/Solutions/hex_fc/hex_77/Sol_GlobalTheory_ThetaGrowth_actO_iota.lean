-- Prove2me | solution 1 for GlobalTheory.ThetaGrowth.actO_iota
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:15:05.079643+00:00
-- url     : https://prove2.me/submissions/bd6388b7-c7cf-4254-997e-52e8efdce1fe

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_e3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevIteratedOneParameterSubgroups
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralCompactLe
import Theorems.hex_2f.hex_1e.Thm_GlobalTheory_FockCompare_Chart_pi_iota
import Theorems.hex_c0.hex_ea.Thm_GlobalTheory_FockCompare_Chart_real_ext
import Theorems.hex_09.hex_8e.Thm_GlobalTheory_FockCompare_Chart_real_iota
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_97.hex_30.Thm_GlobalTheory_WeilVacMove_compAt_actO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Topology Pointwise ENNReal
open GlobalTheory GlobalTheory.ThetaGrowth
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.ThetaGrowth
theorem _root_.solution (hc : Chart θ σ) (g : GA D S) (h : GA D T) (t : ℝ) (u : RW T S) :
    iotaW σ T S (t • mov θ g h u) = actO S T g h (iotaW σ T S (t • u)) := by
  refine hc.real_ext (V := T) (W := S) (hc.real_iota T S _) ?_ ?_
  · show (actO S T g h (iotaW σ T S (t • u))).map (finPart D) = 0
    have : (iotaW σ T S (t • u)).map (finPart D) = 0 := hc.real_iota T S _
    unfold actO
    rw [Matrix.map_mul, Matrix.map_mul, this, Matrix.mul_zero, Matrix.zero_mul]
  · funext τ
    have e : compAt θ τ (iotaW σ T S (t • u)) = t • Matrix.of (u τ) := congrFun (hc.pi_iota T S (t • u)) τ
    rw [hc.pi_iota]
    show _ = compAt θ τ (actO S T g h (iotaW σ T S (t • u)))
    rw [GlobalTheory.WeilVacMove.compAt_actO, e, Matrix.mul_smul, Matrix.smul_mul]
    rfl
end GlobalTheory.ThetaGrowth
