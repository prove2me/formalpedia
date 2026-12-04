-- Prove2me | solution 1 for Formalism.L2.Ker.KS.MM.inter_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:48:44.897623+00:00
-- url     : https://prove2.me/submissions/3a88ef71-a511-4875-9ca9-434351cc768e

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_1e.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated
import Definitions.hex_e1.hex_98.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualFourfoldCurveIdealLattice
import Theorems.hex_ea.hex_4b.Thm_Formalism_L2_Ker_KS_MM_opU_map
import Theorems.hex_e5.hex_01.Thm_Formalism_L2_Ker_KS_MM_isReps_map
import Theorems.hex_27.hex_8d.Thm_Formalism_L2_Ker_KS_MM_relIdx_map
import Theorems.hex_e0.hex_b7.Thm_Formalism_L2_Ker_KS_MM_semiChar_map
import Theorems.hex_9f.hex_5d.Thm_Formalism_L2_Ker_KS_MM_fixedBy_map
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_ed.hex_2b.Thm_Formalism_L2_Th1_H_interReps
import Theorems.hex_92.hex_d3.Thm_Formalism_L2_Th1_H_repsExist
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.KS Formalism.L2.Ker.KS.MM
open Formalism.MainNotions Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open Formalism.L2.Th1.F (cmTheta)
open Formalism.L2.Th1.GD (LocNorm)
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace Formalism.L2.Ker.KS.MM
theorem _root_.solution (H : Sesq V) (H' : Sesq W) (hH : IsHerm H) (hH' : IsHerm H') (R : V ≃ₗ[ℂ] W)
    (hR : IsIsom H H' (R : V →ₗ[ℂ] W)) (Λ₁ Λ₂ : AddSubgroup V) (α : V → ℂ) (α' : W → ℂ) (hα : ∀ x, α' (R x) = α x)
    (hS : IsSemiChar H Λ₂ α) (hidx : relIdx Λ₁ Λ₂ ≠ 0) (F : V → ℂ) (F' : W → ℂ) (hF' : ∀ x, F' (R x) = F x)
    (hF : F ∈ fixedBy H α Λ₁) (z : V) :
    inter H' α' (imgLat (R : V →ₗ[ℂ] W) Λ₁) (imgLat (R : V →ₗ[ℂ] W) Λ₂) F' (R z) = inter H α Λ₁ Λ₂ F z := by
  obtain ⟨S, hSr⟩ := (repsExist V Λ₁ Λ₂ hidx).1
  rw [interReps V H hH Λ₁ Λ₂ α hS F hF S hSr z,
    interReps W H' hH' _ _ α' (semiChar_map H H' R hR Λ₂ α α' hα hS) F' (fixedBy_map H H' R hR Λ₁ α α' hα F F' hF' hF) _
      (isReps_map R hSr) (R z), relIdx_map]
  congr 1
  unfold sumU
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ => ?_
  show α' (R x) * opU H' (R x) F' (R z) = _
  rw [hα, opU_map H H' R hR F F' hF']
end Formalism.L2.Ker.KS.MM
