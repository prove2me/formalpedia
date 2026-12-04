-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.phiQ_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T17:43:31.090818+00:00
-- url     : https://prove2.me/submissions/2bd86c8a-497d-4df8-8708-2307b346f7eb

import Definitions.hex_fd.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LinearFormRadicalRankOne
import Definitions.hex_54.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OuterProductMatrix
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val


section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBH
open Dx2.Split Dx2.SplitM
variable {k j ρ : ℕ}
private theorem measurePreserving_prod_map {α β γ δ : Type*} {mα : MeasureSpace α} {mβ : MeasureSpace β} {mγ : MeasureSpace γ}
    {mδ : MeasureSpace δ} {f : α → β} {g : γ → δ}
    (hf : MeasurePreserving f volume volume) (hg : MeasurePreserving g volume volume)
    [SFinite (volume : Measure α)] [SFinite (volume : Measure γ)] :
    MeasurePreserving (Prod.map f g) (volume : Measure (α × γ)) (volume : Measure (β × δ)) :=
  hf.prod hg
end Formalism.FourierDecayAlt.P.PBH
namespace Formalism.FourierDecayAlt.P.PBH
open Dx2.Split Dx2.SplitM
variable {k j ρ : ℕ}
end Formalism.FourierDecayAlt.P.PBH
namespace Formalism.FourierDecayAlt.P.PBH
open Dx2.Split Dx2.SplitM
variable {k j ρ : ℕ}
end Formalism.FourierDecayAlt.P.PBH
namespace Formalism.FourierDecayAlt.P.PBH
open Dx2.Split Dx2.SplitM
variable {k j ρ : ℕ}
end Formalism.FourierDecayAlt.P.PBH
end
end

set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Dx2.Split Dx2.SplitM
variable {k j ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution : MeasurePreserving (phiQ (k := k) (j := j) (ρ := ρ)) volume volume := by
  haveI hP : ∀ {α β : Type} [MeasureSpace α] [MeasureSpace β] [SFinite (volume : Measure α)]
      [SFinite (volume : Measure β)], SFinite (volume : Measure (α × β)) := fun {_ _} _ _ _ _ => inferInstance
  have hw : ∀ v : Fin j → ℂ, G.wMat j *ᵥ v = fun i : Fin j => v i.rev := by
    intro v; funext i; simp [G.wMat, Matrix.mulVec, dotProduct]
  have hr : MeasurePreserving (fun v : Fin j → ℂ => fun i : Fin j => v i.rev) volume volume := by
    have := volume_measurePreserving_piCongrLeft (fun _ : Fin j => ℂ) Fin.revPerm
    convert this using 1
    funext v i
    obtain ⟨i', rfl⟩ := Fin.revPerm.surjective i
    first
    | (rw [MeasurableEquiv.piCongrLeft_apply_apply]; simp)
    | (rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]; simp)
  have hn : MeasurePreserving (fun v : Fin j → ℂ => -(G.wMat j *ᵥ v)) volume volume := by
    simp_rw [hw]
    first
    | exact (Measure.measurePreserving_neg volume).comp hr
    | exact (volume_preserving_pi fun _ => Measure.measurePreserving_neg (volume : Measure ℂ)).comp hr
  exact measurePreserving_prod_map (measurePreserving_prod_map hn (MeasurePreserving.id _)) (MeasurePreserving.id _)
end Formalism.FourierDecayAlt.P.PBH
