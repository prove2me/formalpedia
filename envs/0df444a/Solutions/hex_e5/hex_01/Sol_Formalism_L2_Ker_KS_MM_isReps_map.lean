-- Prove2me | solution 1 for Formalism.L2.Ker.KS.MM.isReps_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:24:12.209477+00:00
-- url     : https://prove2.me/submissions/1c22834d-b717-470b-9382-b08f332132fc

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_1e.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated
import Definitions.hex_e1.hex_98.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualFourfoldCurveIdealLattice
import Theorems.hex_a7.hex_96.Thm_Formalism_L2_Ker_KS_MM_mem_imgLat
import Theorems.hex_14.hex_5a.Thm_Formalism_L2_Ker_KS_MM_apply_mem_imgLat
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_89.hex_93.Thm_PI_UnitaryGroupMassFormula_UnitDetRoot_mem_imgLat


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
theorem _root_.solution (R : V ≃ₗ[ℂ] W) {Λ₁ Λ₂ : AddSubgroup V} {S : Finset V} (h : IsReps Λ₁ Λ₂ S) :
    IsReps (imgLat (R : V →ₗ[ℂ] W) Λ₁) (imgLat (R : V →ₗ[ℂ] W) Λ₂) (S.map R.toEquiv.toEmbedding) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    exact (apply_mem_imgLat R _ y).2 (h.1 y hy)
  · intro x hx y hy hxy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.1 hy
    have h1 : R (x' - y') ∈ imgLat (R : V →ₗ[ℂ] W) Λ₁ := by
      rw [map_sub]
      exact hxy
    rw [h.2.1 x' hx' y' hy' ((apply_mem_imgLat R _ _).1 h1)]
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := h.2.2 (R.symm y) ((mem_imgLat R _ y).1 hy)
    refine ⟨R x, Finset.mem_map.2 ⟨x, hx, rfl⟩, ?_⟩
    rw [mem_imgLat, map_sub, R.symm_apply_apply]
    exact hxy
end Formalism.L2.Ker.KS.MM
