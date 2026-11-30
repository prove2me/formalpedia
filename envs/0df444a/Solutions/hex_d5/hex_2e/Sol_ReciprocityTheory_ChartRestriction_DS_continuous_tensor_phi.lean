-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.continuous_tensor_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:23:24.263379+00:00
-- url     : https://prove2.me/submissions/655e750b-d35e-46f2-8619-be0a52a3ac21

import Definitions.hex_7b.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_HasDerivAtInvExpCurveEntry
import Definitions.hex_c4.hex_bd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_ContinuousUnitaryMatrix
import Theorems.hex_46.hex_34.Thm_ReciprocityTheory_ChartRestriction_DS_tensor_phi_of_unitary
import Theorems.hex_ae.hex_d6.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_continuous_umat__94dcebdcc903
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (dual : Bool) (c d : Fin n) :
    Continuous (fun g : Formalism.REAL.UJ ε => oa1Phi dual (Formalism.MainNotions.S.umat g) c d) := by
  have he : Continuous (fun g : Formalism.REAL.UJ ε => Formalism.MainNotions.S.umat g c d) :=
    (continuous_apply d).comp ((continuous_apply c).comp continuous_umat')
  cases dual
  · exact he
  · have hfun : (fun g : Formalism.REAL.UJ ε => oa1Phi true (Formalism.MainNotions.S.umat g) c d) = fun g =>
        (if ε d then (1 : ℂ) else -1) * star (Formalism.MainNotions.S.umat g c d) * (if ε c then (1 : ℂ) else -1) := by
      funext g
      rw [tensor_phi_of_unitary (g := Formalism.MainNotions.S.umat g) (show inUJ ε (Formalism.MainNotions.S.umat g) from g.2) true c d]
      rfl
    rw [hfun]
    exact (continuous_const.mul he.star).mul continuous_const
end ReciprocityTheory.ChartRestriction.DS
