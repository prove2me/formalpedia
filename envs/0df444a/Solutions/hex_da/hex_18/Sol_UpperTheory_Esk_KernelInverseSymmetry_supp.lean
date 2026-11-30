-- Prove2me | solution 1 for UpperTheory.Esk.KernelInverseSymmetry.supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:32:46.869813+00:00
-- url     : https://prove2.me/submissions/6dfd451b-84ba-4084-a716-743d0fe2013f

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_89.hex_9c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelInverseSymmetry
import Theorems.hex_a4.hex_75.Thm_UpperTheory_Esk_KernelInverseSymmetry_ee_mem
import Theorems.hex_0c.hex_6d.Thm_UpperTheory_Esk_Dat_mk_smulO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelInverseSymmetry
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelInverseSymmetry
theorem _root_.solution (γ : PG F) (ω : D.Om) (x : Gf) (h : D.ee ((D.rep ω)⁻¹ * (D.j γ.out)⁻¹ * x) ≠ 0) :
    γ • ω = (show D.Om from (x : Gf ⧸ D.H)) := by
  have hm := ee_mem D _ h
  rw [mul_assoc] at hm
  have e : ((D.rep ω : Gf) : Gf ⧸ D.H) = (((D.j γ.out)⁻¹ * x : Gf) : Gf ⧸ D.H) := QuotientGroup.eq.2 hm
  have hω : ((D.rep ω : Gf) : Gf ⧸ D.H) = ω := Quotient.out_eq ω
  have hγ : ((γ.out : GL (Fin 2) F) : PG F) = γ := Quotient.out_eq γ
  have key : ((γ.out : GL (Fin 2) F) : PG F) • (show D.Om from (((D.j γ.out)⁻¹ * x : Gf) : Gf ⧸ D.H)) =
      (show D.Om from (x : Gf ⧸ D.H)) := by
    rw [D.mk_smulO, mul_inv_cancel_left]
  rw [← hω, e]
  rw [hγ] at key
  exact key
end UpperTheory.Esk.KernelInverseSymmetry
