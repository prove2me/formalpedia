-- Prove2me | solution 1 for GlobalTheory.UnitLemma.ProdId.idem_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:20:56.785474+00:00
-- url     : https://prove2.me/submissions/72bbecc5-672b-488e-a5d9-ab8432ae0b87

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_6c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitLemmaSelfAdjointLieOfCountLimitDescent
import Definitions.hex_35.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GramDetEqNormMulGramDetOne
import Definitions.hex_47.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesOfSeparableCharPolyStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_91.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountProdOfIdempotentSeparableStatement
import Definitions.hex_7d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgIdentityProdOfUnitResultant
import Theorems.hex_cf.hex_39.Thm_GlobalTheory_UnitLemma_ProdId_aeval_lift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.ProdId
open GlobalTheory.UnitLemma Polynomial GlobalTheory.UnitLemma.Orbit
variable {K : UQ}
namespace GlobalTheory.UnitLemma.ProdId
theorem _root_.solution (B C : InvAlg K) (p q : K.O[X]) (hp : p.map (algebraMap K.O K.E) = B.P)
    (hq : q.map (algebraMap K.O K.E) = C.P) (h : IsCoprime p q) :
    ((1, 0) : B.A × C.A) ∈ Algebra.adjoin K.O ({(B.g, C.g)} : Set (B.A × C.A)) := by
  obtain ⟨a, b, hab⟩ := h
  have e : ((1, 0) : B.A × C.A) = aeval ((B.g, C.g) : B.A × C.A) (b * q) := by
    have h1 := Polynomial.aeval_algHom_apply (AlgHom.fst K.O B.A C.A) (B.g, C.g) (b * q)
    have h2 := Polynomial.aeval_algHom_apply (AlgHom.snd K.O B.A C.A) (B.g, C.g) (b * q)
    refine Prod.ext ?_ ?_
    · refine Eq.trans ?_ h1
      have := congrArg (aeval B.g) hab
      rw [map_add, map_mul, aeval_lift B p hp, mul_zero, zero_add, map_one] at this
      exact this.symm
    · refine Eq.trans ?_ h2
      change 0 = aeval C.g (b * q)
      rw [map_mul, aeval_lift C q hq, mul_zero]
  rw [e]
  exact aeval_mem_adjoin_singleton _ _
end GlobalTheory.UnitLemma.ProdId
