-- Prove2me | solution 1 for Formalism.L2.Ker.KS.MM.semiChar_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:06:39.100058+00:00
-- url     : https://prove2.me/submissions/a81d2af3-8164-42e2-a257-ee58ce33ade8

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_1e.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated
import Definitions.hex_e1.hex_98.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualFourfoldCurveIdealLattice
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add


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
theorem _root_.solution (H : Sesq V) (H' : Sesq W) (R : V ≃ₗ[ℂ] W) (hR : IsIsom H H' (R : V →ₗ[ℂ] W)) (Λ : AddSubgroup V)
    (α : V → ℂ) (α' : W → ℂ) (hα : ∀ x, α' (R x) = α x) (h : IsSemiChar H Λ α) :
    IsSemiChar H' (imgLat (R : V →ₗ[ℂ] W) Λ) α' := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    show α' (R x) = 1 ∨ α' (R x) = -1
    rw [hα]
    exact h.1 x hx
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    show α' (R x + R y) = α' (R x) * α' (R y) * Complex.exp ((Real.pi : ℂ) * Complex.I * (altE H' (R x) (R y) : ℂ))
    have h1 : altE H' (R x) (R y) = altE H x y := by
      unfold altE
      rw [show H' (R x) (R y) = H x y from hR x y]
    rw [← map_add, hα, hα, hα, h1]
    exact h.2 x hx y hy
end Formalism.L2.Ker.KS.MM
