-- Prove2me | solution 1 for GlobalTheory.WeilTieCompare.isChange_kap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:58:59.695288+00:00
-- url     : https://prove2.me/submissions/689f4857-c7b4-4288-bb2c-472e91191db1

import Mathlib
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_21.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_OmegaUpDownForms
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_b1.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsDetRoot
import Definitions.hex_05.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsSplitIdemIff
import Theorems.hex_83.hex_9c.Thm_GlobalTheory_WeilTieCompare_topRing
import Theorems.hex_8c.hex_ef.Thm_GlobalTheory_WeilTieCompare_hHom_kap
import Theorems.hex_08.hex_81.Thm_GlobalTheory_WeilTieCompare_actHom_kap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.WeilTieCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.WeilTieCompare
theorem _root_.solution {A B : HSp D} (hr : A.rank ≤ B.rank) : IsChange (kap A B) id := by
  have := topRing D
  refine ⟨continuous_const.matrix_mul continuous_id, continuous_const.matrix_mul continuous_id, fun x y => ?_,
    fun x => ⟨?_, ?_⟩, fun c x => Matrix.mul_smul (HeisenbergWeilMatrices.gramInvA A)ᵀ c x, actHom_kap hr⟩
  · unfold symplH sympl
    rw [hHom_kap hr]
    rfl
  · rintro ⟨γ, hγ⟩
    refine ⟨A.gramᵀ * γ, ?_⟩
    rw [← (kap A B).symm_apply_apply x, ← hγ]
    exact Matrix.map_mul (f := incA D)
  · rintro ⟨γ, rfl⟩
    exact ⟨(A.gram⁻¹)ᵀ * γ, Matrix.map_mul (f := incA D)⟩
end GlobalTheory.WeilTieCompare
