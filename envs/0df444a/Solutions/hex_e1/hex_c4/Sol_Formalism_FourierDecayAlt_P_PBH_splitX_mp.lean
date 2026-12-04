-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.splitX_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:41:16.310543+00:00
-- url     : https://prove2.me/submissions/896dc22a-2135-477c-9db1-aedd2b7b2fef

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
theorem _root_.solution : MeasurePreserving (splitX (k := k) (j := j) (ρ := ρ)) volume volume := by
  haveI a0_ : SFinite (volume : Measure (ℝ)) := inferInstance
  haveI a1_ : SFinite (volume : Measure (ℂ)) := inferInstance
  haveI a2_ : SFinite (volume : Measure (Fin j → ℂ)) := inferInstance
  haveI a3_ : SFinite (volume : Measure (Fin j → ℝ)) := inferInstance
  haveI a4_ : SFinite (volume : Measure (G.UT j → ℂ)) := inferInstance
  haveI a5_ : SFinite (volume : Measure (Fin (2 * ρ + k + 1) → ℂ)) := inferInstance
  haveI a6_ : SFinite (volume : Measure (Fin (2 * ρ + k + 1) → Fin j → ℂ)) := inferInstance
  haveI a7_ : SFinite (volume : Measure (Fin (2 * (1 + ρ) + k + 1) → Fin j → ℂ)) := inferInstance
  haveI a8_ : SFinite (volume : Measure (Fin (2 * ρ + k + 1) → Fin 1 → ℂ)) := inferInstance
  haveI a9_ : SFinite (volume : Measure (G.UT 1 → ℂ)) := inferInstance
  haveI a10_ : SFinite (volume : Measure (Fin 1 → ℝ)) := inferInstance
  haveI a11_ : SFinite (volume : Measure (Fin 1 → Fin j → ℂ)) := inferInstance
  haveI a12_ : SFinite (volume : Measure (G.UT (j + 1) → ℂ)) := inferInstance
  haveI a13_ : SFinite (volume : Measure (Fin (j + 1) → ℝ)) := inferInstance
  haveI a14_ : SFinite (volume : Measure (Fin (2 * ρ + k + 1) → Fin (j + 1) → ℂ)) := inferInstance
  haveI hP : ∀ {α β : Type} [MeasureSpace α] [MeasureSpace β] [SFinite (volume : Measure α)]
      [SFinite (volume : Measure β)], SFinite (volume : Measure (α × β)) := fun {_ _} _ _ _ _ => inferInstance
  have h0 : MeasurePreserving (fun x1 : Fin (2 * (1 + ρ) + k + 1) → Fin j → ℂ =>
      fun i : U.Ix k 1 ρ => x1 (U.eB k 1 ρ i)) volume volume := by
    have := volume_measurePreserving_piCongrLeft (fun _ : U.Ix k 1 ρ => Fin j → ℂ) (U.eB k 1 ρ).symm
    convert this using 1
    funext x1 i
    obtain ⟨i', rfl⟩ := (U.eB k 1 ρ).symm.surjective i
    first
    | simp [MeasurableEquiv.piCongrLeft_apply_apply]
    | simp [Equiv.piCongrLeft_apply_apply]
  have h1 : MeasurePreserving (fun x : U.Ix k 1 ρ → Fin j → ℂ =>
      ((fun i : Fin 1 ⊕ Fin (2 * ρ + k + 1) => x (Sum.inl i)), (fun i : Fin 1 => x (Sum.inr i)))) volume volume :=
    measurePreserving_sumPiEquivProdPi (fun _ => volume)
  have h2 : MeasurePreserving (fun x : Fin 1 ⊕ Fin (2 * ρ + k + 1) → Fin j → ℂ =>
      ((fun i : Fin 1 => x (Sum.inl i)), (fun i : Fin (2 * ρ + k + 1) => x (Sum.inr i)))) volume volume :=
    measurePreserving_sumPiEquivProdPi (fun _ => volume)
  have h3 := MeasurePreserving.comp (measurePreserving_prod_map (MeasurePreserving.prod
    (volume_preserving_funUnique (Fin 1) (Fin j → ℂ))
    (MeasurePreserving.id (volume : Measure (Fin (2 * ρ + k + 1) → Fin j → ℂ))))
    (volume_preserving_funUnique (Fin 1) (Fin j → ℂ)))
    (MeasurePreserving.comp (measurePreserving_prod_map h2 (MeasurePreserving.id (volume : Measure (Fin 1 → Fin j → ℂ))))
      (MeasurePreserving.comp h1 h0))
  exact h3
end Formalism.FourierDecayAlt.P.PBH
