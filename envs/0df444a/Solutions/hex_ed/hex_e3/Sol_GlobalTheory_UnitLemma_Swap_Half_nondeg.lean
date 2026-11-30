-- Prove2me | solution 1 for GlobalTheory.UnitLemma.Swap.Half.nondeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:40:35.436325+00:00
-- url     : https://prove2.me/submissions/a9b1e8d1-0456-4416-b145-795582927607

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_14.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DualLattice
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightedCountStableLatticesProductDescentGLStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_5a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaGramDetEqOneOfSelfDualLatticeStatement
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentity
import Theorems.hex_05.hex_c5.Thm_GlobalTheory_UnitLemma_Swap_eq_zero_of_trace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Swap
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Orbit Polynomial
variable {K : UQ}
variable {C : Type} [CommRing C] [Algebra K.E C] [Algebra K.O C] [IsScalarTower K.O K.E C] [Module.Finite K.E C]
open GlobalTheory.UnitLemma.Swap.Half
variable {B : InvAlg K} {e : B.A} {π : B.A →ₐ[K.E] C}
namespace GlobalTheory.UnitLemma.Swap.Half
theorem _root_.solution (h : Half B e π) (hs : B.P.Separable) : (Algebra.traceForm K.E C).Nondegenerate := by
  have key : ∀ x : C, (∀ w : C, Algebra.trace K.E C (x * w) = 0) → x = 0 := by
    intro x hx
    obtain ⟨y, rfl⟩ := h.surj x
    have h0 : e * y = 0 := by
      refine eq_zero_of_trace B.g hs (e * y) fun w => ?_
      rw [mul_assoc, h.tr, map_mul]
      exact hx (π w)
    exact (h.ker y).2 h0
  refine ⟨fun x hx => key x fun w => ?_, fun x hx => key x fun w => ?_⟩
  · have h1 := hx w
    rwa [Algebra.traceForm_apply] at h1
  · have h1 := hx w
    rwa [Algebra.traceForm_apply, mul_comm] at h1
end GlobalTheory.UnitLemma.Swap.Half
