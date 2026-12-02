-- Prove2me | solution 1 for Formalism.L2.AlgTh.ImageLatticeRepresentatives.isReps_img
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:41:20.782955+00:00
-- url     : https://prove2.me/submissions/fd278222-decf-47f3-80b2-4169ce7e9bfa

import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_f7.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormInter
import Theorems.hex_aa.hex_c6.Thm_Formalism_L2_AlgTh_ImageLatticeRepresentatives_mem_imgLat
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsPosDef IsLat IsReps IsSemiChar imgLat Th alphaQ opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData TripleData tripleMu)
open Formalism.L2.Th1.GD (LocNorm)
open Formalism.L2.AlgTh.ImageLatticeRepresentatives
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace Formalism.L2.AlgTh.ImageLatticeRepresentatives
theorem _root_.solution (g : V ≃ₗ[ℂ] W) {A B : AddSubgroup V} {S : Finset V} (hS : IsReps A B S) [DecidableEq W] :
    IsReps (imgLat (g : V →ₗ[ℂ] W) A) (imgLat (g : V →ₗ[ℂ] W) B) (S.image g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
    rw [mem_imgLat]
    simpa using hS.1 s hs
  · intro x hx y hy hxy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hy
    rw [mem_imgLat, ← map_sub] at hxy
    simp only [LinearEquiv.symm_apply_apply] at hxy
    rw [hS.2.1 s hs t ht hxy]
  · intro y hy
    rw [mem_imgLat] at hy
    obtain ⟨s, hs, hys⟩ := hS.2.2 _ hy
    refine ⟨g s, Finset.mem_image_of_mem _ hs, ?_⟩
    rw [mem_imgLat, map_sub]
    simpa using hys
end Formalism.L2.AlgTh.ImageLatticeRepresentatives
