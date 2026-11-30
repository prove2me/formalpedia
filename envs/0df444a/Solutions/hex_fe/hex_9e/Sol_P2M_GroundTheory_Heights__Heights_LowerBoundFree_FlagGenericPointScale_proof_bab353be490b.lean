-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointScale_proof_bab353be490b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:26:27.402064+00:00
-- url     : https://prove2.me/submissions/82d467d5-3b80-49bb-8e71-8e59cd1ec377

import Mathlib
import Definitions.hex_aa.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineAlt
import Definitions.hex_23.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagGenPtScale
import Theorems.hex_f0.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointScale_scaleHom_scaleHom_dc6904c41a90
import Theorems.hex_e4.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointScale_scaleHom_genPtR_c89a5da9409c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo FlagModelAlt
open FlagGenericPointScale
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace FlagGenericPointScale
theorem _root_.solution : FlagGenericPointScale.Statement := by
  intro II Ψ _ _ K _ ι _ Ω _ _ E _ _ D Pl R _ x V α hα F
  have key : aeval (genPtR Pl (fun p => α (Sum.inl p.1) * x p) (fun q m c => α (Sum.inr q) * V q m c)) F =
      scaleHom D α (aeval (genPtR Pl x V) F) := by
    have := comp_aeval_apply (f := genPtR Pl x V) ((scaleHom D α).restrictScalars ℤ) F
    rw [AlgHom.restrictScalars_apply] at this
    rw [this]
    exact congrArg (fun f => aeval f F) (funext fun j => by
      rw [AlgHom.restrictScalars_apply, scaleHom_genPtR])
  rw [key]
  let t : K ⊕ (Ψ × Fin (D.N - 1)) → R := fun β => ((hα β).unit⁻¹ : Rˣ)
  have ht : ∀ β, α β * t β = 1 := fun β => (hα β).mul_val_inv
  constructor
  · intro h0
    rw [← scaleHom_scaleHom D t α ht (aeval (genPtR Pl x V) F), h0, map_zero]
  · intro h0
    rw [h0, map_zero]
end FlagGenericPointScale
end GroundTheory.Heights₂.Heights.LowerBoundFree
