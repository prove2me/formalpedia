-- Prove2me | solution 1 for GlobalTheory.exists_algebraMap_sub_mem_of_isMaximal_of_isAlgClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:50:18.037605+00:00
-- url     : https://prove2.me/submissions/ffaf18f7-efd4-4603-91fa-1dc0e3a40411

import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_88.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.EtC
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (k B : Type) [Field k] [IsAlgClosed k]
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B] (P : Ideal B) [hP : P.IsMaximal] (b : B) :
    ∃ c : k, b - algebraMap k B c ∈ P := by
  letI := Ideal.Quotient.field P
  haveI : Module.Finite k (B ⧸ P) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ P)
  let φ : (B ⧸ P) →ₐ[k] k := IsAlgClosed.lift
  refine ⟨φ (Ideal.Quotient.mk P b), ?_⟩
  have h : algebraMap k (B ⧸ P) (φ (Ideal.Quotient.mk P b)) = Ideal.Quotient.mk P b := by
    apply φ.toRingHom.injective
    simp
  have h2 : Ideal.Quotient.mk P (algebraMap k B (φ (Ideal.Quotient.mk P b))) =
      algebraMap k (B ⧸ P) (φ (Ideal.Quotient.mk P b)) := rfl
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h2, h, sub_self]
end GlobalTheory
