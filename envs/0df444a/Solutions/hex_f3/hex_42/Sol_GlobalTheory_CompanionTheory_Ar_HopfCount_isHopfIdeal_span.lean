-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HopfCount.isHopfIdeal_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:30:07.385616+00:00
-- url     : https://prove2.me/submissions/eb158043-63bc-40cd-8efe-444a8c7dce13

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_72.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrobeniusStableSubspaceElementStatement
import Definitions.hex_15.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SubspaceContainsUnitStatement
import Definitions.hex_0d.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NilpotentDerivationRankStatement
import Definitions.hex_e7.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultiplicativeDerivationRankStatement
import Definitions.hex_41.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveElementPowersIndepStatement
import Definitions.hex_73.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveDerivationPairing
import Theorems.hex_7d.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_HopfCount_antipode_prim
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_f5.hex_91.Thm_GlobalTheory_IsPrimitiveElem_counit_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HopfCount
open Coalgebra
variable {k : Type} [Field k] {A : Type} [CommRing A] [HopfAlgebra k A]
namespace GlobalTheory.CompanionTheory.Ar.HopfCount
theorem _root_.solution {f : A}
    (hf' : comul (R := k) f = f ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] f) :
    (Ideal.span {f}).IsHopfIdeal k := by
  have h0 : counit (R := k) f = 0 := GlobalTheory.IsPrimitiveElem.counit_eq_zero (R := k) hf'
  refine { counit_eq_zero := ?_, map_mkQ_comul_eq_zero := ?_, antipode_mem := ?_ }
  · intro x hx
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    have := Bialgebra.counit_mul (R := k) a f
    simp [h0]
  · intro x hx
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    have hz : Ideal.Quotient.mkₐ k (Ideal.span {f}) f = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self f)
    have : (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k (Ideal.span {f}))
        (Ideal.Quotient.mkₐ k (Ideal.span {f}))) (comul (R := k) (a * f)) = 0 := by
      rw [Bialgebra.comul_mul, map_mul, hf', map_add]
      simp [hz]
    exact this
  · intro x hx
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    have : HopfAlgebra.antipode k (a * f) = HopfAlgebra.antipode k a * (- f) := by
      rw [← antipode_prim (k := k) hf']
      exact map_mul (HopfAlgebra.antipodeAlgHom k A) a f
    rw [this]
    exact Ideal.mul_mem_left _ _ (neg_mem (Ideal.mem_span_singleton_self f))
end GlobalTheory.CompanionTheory.Ar.HopfCount
