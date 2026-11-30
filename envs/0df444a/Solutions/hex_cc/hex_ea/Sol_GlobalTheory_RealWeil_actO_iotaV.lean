-- Prove2me | solution 1 for GlobalTheory.RealWeil.actO_iotaV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:19:48.762632+00:00
-- url     : https://prove2.me/submissions/16cabcda-1619-4822-892b-eff953cc03d0

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_2c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousFourierGau
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_13.hex_10.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfAeFundamentalDomain
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharacterHalfSymplecticFormRealPoint
import Definitions.hex_93.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealSymplecticFormAlternatingInvariantDefinite
import Definitions.hex_b9.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FockVacuumAnnihilationEquationRealCoordinates
import Definitions.hex_f8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaNormSqSumHeisenbergTranslatesDistinctChars
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Theorems.hex_62.hex_f5.Thm_GlobalTheory_RealWeil_cpt_blk
import Theorems.hex_4c.hex_3f.Thm_GlobalTheory_RealWeil_real_iotaV
import Theorems.hex_96.hex_34.Thm_GlobalTheory_RealWeil_mM_apply
import Theorems.hex_2f.hex_1e.Thm_GlobalTheory_FockCompare_Chart_pi_iota
import Theorems.hex_c0.hex_ea.Thm_GlobalTheory_FockCompare_Chart_real_ext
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ContDiff ComplexOrder BoundedContinuousFunction
open GlobalTheory GlobalTheory.RealWeil
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
open Classical
namespace GlobalTheory.RealWeil
theorem _root_.solution (hc : Chart θ σ) (g : GA D S) (h : GA D T) (v : Ix S T → ℂ) :
    actO S T g h (iotaV σ S T v) = iotaV σ S T (mM θ S T (g, h) *ᵥ v) := by
  refine hc.real_ext (V := T) (W := S) ?_ (real_iotaV hc _) ?_
  · show (actO S T g h (iotaV σ S T v)).map (finPart D) = 0
    unfold actO
    rw [Matrix.map_mul, Matrix.map_mul, real_iotaV hc, Matrix.mul_zero, Matrix.zero_mul]
  · funext τ
    have e : ∀ v, compAt θ τ (iotaV σ S T v) = cpt v τ := fun v => congrFun (hc.pi_iota T S (unvecL v)) τ
    show compAt θ τ (actO S T g h (iotaV σ S T v)) = compAt θ τ (iotaV σ S T (mM θ S T (g, h) *ᵥ v))
    rw [GlobalTheory.WeilVacMove.compAt_actO, e, e, mM_apply, cpt_blk]
end GlobalTheory.RealWeil
