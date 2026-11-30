-- Prove2me | solution 1 for Formalism.IndefR.SchurOrthogonalityAlt.commutant_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:22:21.576156+00:00
-- url     : https://prove2.me/submissions/b599fb7c-442d-4678-a5f2-205e366b5486

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_d1.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_HaarTransfer_SchurClosable
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_00.hex_20.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SchurClosable
import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Theorems.hex_a4.hex_05.Thm_Formalism_IndefR_SchurOrthogonalityAlt_exists_gt_of_UJ
import Theorems.hex_66.hex_5f.Thm_Formalism_IndefR_SchurOrthogonalityAlt_piR_inner
import Theorems.hex_d2.hex_f7.Thm_Formalism_MainNotions_BridgeCSchur_schur_bounded


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology
open scoped InnerProductSpace ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
namespace Formalism.IndefR.SchurOrthogonalityAlt
theorem _root_.solution (M : DSModel V S) (τ : D.what₂.Tau) :
    ∀ B : M.H τ →L[ℂ] M.H τ, (∀ g, B.comp (piR M τ g) = (piR M τ g).comp B) →
      ∃ c : ℂ, B = c • ContinuousLinearMap.id ℂ (M.H τ) := by
  haveI : CompleteSpace (M.H τ) := (M.ds τ).1
  intro B hB
  have hstar : ∀ g, star (piR M τ g) = piR M τ g⁻¹ := by
    intro g
    rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    rw [← piR_inner M τ g, ← ContinuousLinearMap.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      ContinuousLinearMap.one_apply]
  obtain ⟨c, hc⟩ := Formalism.MainNotions.BridgeCSchur.schur_bounded (Set.range (piR M τ))
    (by rintro U ⟨g, rfl⟩; exact ⟨g⁻¹, (hstar g).symm⟩)
    (by
      intro W hW hinv
      apply (M.ds τ).2.2.2.1 W hW
      intro h hh v hv
      obtain ⟨g, hg⟩ := exists_gt_of_UJ M τ hh
      rw [← hg]
      exact hinv _ ⟨g, rfl⟩ v hv)
    B (by rintro U ⟨g, rfl⟩; exact hB g)
  exact ⟨c, by rw [hc]; rfl⟩
end Formalism.IndefR.SchurOrthogonalityAlt
