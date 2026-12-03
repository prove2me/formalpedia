-- Prove2me | solution 1 for GlobalTheory.GoodEtale.noTorsion_of_faithfullyFlat_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T01:24:55.921956+00:00
-- url     : https://prove2.me/submissions/d8176d3a-8541-43d9-9d27-f4e4730da912

import Mathlib
import Definitions.hex_31.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeOver
import Definitions.hex_d5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HartTensorOfFlatStatement
import Definitions.hex_ca.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalMapGalElt
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfGaloisTraceRelationStatement
import Definitions.hex_ed.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisComparisonMapInjectiveOfFlatStatement
import Definitions.hex_41.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisElementDvdOfFormallyUnramifiedStatement
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalizationAtPrimeTensorOfLowHeightStatement
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulDvdOfLocalizationAtPrimeTensorStatement
import Definitions.hex_11.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEtaleOfGaloisDescentHartogs
import Theorems.hex_34.hex_e9.Thm_GlobalTheory_GoodEtale_galMap_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.GoodEtale.galMap_tmul



set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GoodEtale
namespace GlobalTheory.GoodEtale
theorem _root_.solution : ∀ (A R C O : Type) [CommRing A] [CommRing R] [Algebra A R] [CommRing C] [Algebra R C]
    [CommRing O] [Algebra R O] [Module.FaithfullyFlat R O],
    Nonempty (C →ₐ[R] O) → GlobalTheory.GoodEtale.TorsionFreeOver A R C →
    ∀ (a : A), a ≠ 0 → ∀ v : O, algebraMap R O (algebraMap A R a) * v = 0 → v = 0 := by
  intro A R C O _ _ _ _ _ _ _ _ hσ hTF a ha v hv
  obtain ⟨σ⟩ := hσ
  have hRO : Function.Injective (algebraMap R O) :=
    RingHom.FaithfullyFlat.injective (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have hreg : IsSMulRegular R (algebraMap A R a) := by
    intro r s hrs
    simp only [smul_eq_mul] at hrs
    have h0 : algebraMap A R a * (r - s) = 0 := by rw [mul_sub, hrs, sub_self]
    have h1 : algebraMap A R a • algebraMap R C (r - s) = 0 := by
      rw [Algebra.smul_def, ← map_mul, h0, map_zero]
    have h2 := hTF a ha _ h1
    have h3 : algebraMap R O (r - s) = 0 := by
      rw [← σ.commutes, h2, map_zero]
    exact sub_eq_zero.mp (hRO (by rw [h3, map_zero]))
  have hO : IsSMulRegular O (algebraMap R O (algebraMap A R a)) := IsSMulRegular.of_flat hreg
  apply hO
  simp only [smul_eq_mul, mul_zero]
  exact hv
end GlobalTheory.GoodEtale
