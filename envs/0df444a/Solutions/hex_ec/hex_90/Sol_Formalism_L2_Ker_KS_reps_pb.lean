-- Prove2me | solution 1 for Formalism.L2.Ker.KS.reps_pb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:42:00.197002+00:00
-- url     : https://prove2.me/submissions/9ca1044c-e791-446c-aa97-e38244554e10

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_42.hex_99.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_LocNormAmbOfOf
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_61.hex_7b.Thm_Formalism_L2_Th1_H_InterReps_of
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_07.hex_a9.Thm_Formalism_L2_Th1_H_cosetRepsExist
import Theorems.hex_35.hex_32.Thm_Formalism_L2_Th1_H_semicharacterHom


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
open NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.KS
open Formalism.MainNotions Formalism.L2.Col
open Formalism.L2.Th1.H (Sesq IsHerm IsPosDef altE opU dualLat IsSelfDual IsSemiChar fixedBy sumU IsReps relIdx inter Th IsLat matH alphaQ
  CmOK cosetRepsExist InterReps_of semicharacterHom)
open Formalism.L2.Th1.GD (LocNorm)
open Formalism.L2.AlgTh (hSc hPow latPow fnPow LocNormScale LocNormPow LocNormInter)
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (e : V ≃ₗ[ℂ] W)
variable (H : Sesq V) (H' : Sesq W) (hH : ∀ x y, H x y = H' (e x) (e y))
include hH
namespace Formalism.L2.Ker.KS
theorem _root_.solution {Λ₁ Λ₂ : AddSubgroup W} {S : Finset W} (hS : IsReps Λ₁ Λ₂ S) :
    IsReps (pb e Λ₁) (pb e Λ₂) (S.map e.symm.toEquiv.toEmbedding) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    show e (e.symm y) ∈ Λ₂
    rw [e.apply_symm_apply]
    exact hS.1 y hy
  · intro x hx y hy hxy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.1 hy
    have : e (e.symm x' - e.symm y') ∈ Λ₁ := hxy
    rw [map_sub, e.apply_symm_apply, e.apply_symm_apply] at this
    rw [hS.2.1 x' hx' y' hy' this]
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := hS.2.2 (e y) hy
    refine ⟨e.symm x, Finset.mem_map.2 ⟨x, hx, rfl⟩, ?_⟩
    show e (y - e.symm x) ∈ Λ₁
    rwa [map_sub, e.apply_symm_apply]
end Formalism.L2.Ker.KS
