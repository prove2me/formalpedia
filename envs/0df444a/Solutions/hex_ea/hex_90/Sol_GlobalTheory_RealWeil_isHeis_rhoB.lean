-- Prove2me | solution 1 for GlobalTheory.RealWeil.isHeis_rhoB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:29:08.58383+00:00
-- url     : https://prove2.me/submissions/8749c349-d756-4762-8fb7-7f4dbdd7e5d6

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
import Theorems.hex_c5.hex_e2.Thm_GlobalTheory_RealWeil_norm_rhoB
import Theorems.hex_d7.hex_db.Thm_GlobalTheory_RealWeil_rhoB_rhoB
import Theorems.hex_2b.hex_29.Thm_GlobalTheory_RealWeil_continuous_rhoB
import Theorems.hex_ea.hex_8b.Thm_GlobalTheory_RealWeil_im_HM
import Theorems.hex_22.hex_de.Thm_GlobalTheory_RealWeil_iotaV_add
import Theorems.hex_4c.hex_3f.Thm_GlobalTheory_RealWeil_real_iotaV
import Theorems.hex_01.hex_1c.Thm_GlobalTheory_RealWeil_continuous_iotaV
import Theorems.hex_f9.hex_8e.Thm_GlobalTheory_RealWeil_coe_rhoV
import Theorems.hex_2f.hex_1e.Thm_GlobalTheory_FockCompare_Chart_pi_iota
import Theorems.hex_de.hex_0b.Thm_GlobalTheory_OrientedChar_char_symplOH
import Theorems.hex_62.hex_d9.Thm_GlobalTheory_OrientedHeis_heisO_zero
import Theorems.hex_86.hex_11.Thm_GlobalTheory_SplitScalar_heisO_zero
import Theorems.hex_89.hex_c2.Thm_GlobalTheory_WeilVacMove_heisO_zero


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
namespace GlobalTheory.RealWeil
theorem _root_.solution (h : Chart θ σ) (hψ : IsStdChar D ψ (-1)) :
    IsHeis (fun x y => (star y ⬝ᵥ HM S T *ᵥ x).im) (rhoV hψ σ S T) := by
  refine ⟨fun f => QB_ext fun x => ?_, fun u v f => ?_, fun u f => norm_rhoB hψ _ f, fun f => ?_⟩
  · have : iotaV σ S T 0 = 0 := by unfold iotaV; rw [map_zero, AddMonoidHom.map_zero]
    rw [coe_rhoV, this, heisO_zero]
  · have e : ψ (symplOH S T (iotaV σ S T u) (iotaV σ S T v)) =
        Complex.exp (Real.pi * Complex.I * ((star v ⬝ᵥ HM S T *ᵥ u).im : ℂ)) := by
      rw [GlobalTheory.OrientedChar.char_symplOH D θ ψ h.inf hψ S T _ _ (Or.inl (real_iotaV h u)), im_HM u v]
      unfold iotaV
      rw [h.pi_iota, h.pi_iota]
      push_cast
      congr 1
      ring
    show rhoB hψ (iotaV σ S T u) (rhoB hψ (iotaV σ S T v) f) = _ • rhoB hψ (iotaV σ S T (u + v)) f
    rw [rhoB_rhoB, iotaV_add, e]
  · exact (continuous_rhoB hψ f).comp (continuous_iotaV h)
end GlobalTheory.RealWeil
