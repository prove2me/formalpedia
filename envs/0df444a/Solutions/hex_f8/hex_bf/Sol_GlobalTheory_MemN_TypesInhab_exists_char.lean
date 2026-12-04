-- Prove2me | solution 1 for GlobalTheory.MemN.TypesInhab.exists_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:10:59.717528+00:00
-- url     : https://prove2.me/submissions/7df47a72-7bf7-4d31-b34b-93054cbe393f

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_c1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharpoly
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.MemN GlobalTheory.MemN.TypesInhab
namespace GlobalTheory.MemN.TypesInhab
theorem _root_.solution {A : Type} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A] (z : Subalgebra.center ℂ A) {t : A}
    (ht : t ≠ 0) (h : (z : A) * t = 0) : ∃ ω : Subalgebra.center ℂ A →ₐ[ℂ] ℂ, ω z = 0 := by
  have hz : Ideal.span {z} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    obtain ⟨u, hu⟩ := hu.exists_left_inv
    have h1 : (u : A) * z = 1 := congrArg Subtype.val hu
    apply ht
    rw [← one_mul t, ← h1, mul_assoc, h, mul_zero]
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hz
  letI := Ideal.Quotient.field M
  haveI : Module.Finite ℂ (Subalgebra.center ℂ A) :=
    Module.Finite.of_injective (Subalgebra.center ℂ A).val.toLinearMap Subtype.val_injective
  haveI : Module.Finite ℂ (Subalgebra.center ℂ A ⧸ M) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℂ M).toLinearMap (Ideal.Quotient.mkₐ_surjective ℂ M)
  let l : (Subalgebra.center ℂ A ⧸ M) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  refine ⟨l.comp (Ideal.Quotient.mkₐ ℂ M), ?_⟩
  exact (congrArg l (Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.mem_span_singleton_self z)))).trans (map_zero l)
end GlobalTheory.MemN.TypesInhab
