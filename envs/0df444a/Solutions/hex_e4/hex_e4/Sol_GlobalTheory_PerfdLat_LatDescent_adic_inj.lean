-- Prove2me | solution 1 for GlobalTheory.PerfdLat.LatDescent.adic_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:09:38.514349+00:00
-- url     : https://prove2.me/submissions/ec39e0f4-2f82-403a-9fb3-ecda580baae4

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_c4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProjective
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
import Definitions.hex_4b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizedLatticeFiniteProjectiveStatement
import Definitions.hex_77.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDescendsAlongFlatExtensionStatement
import Definitions.hex_5a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageFiniteProjective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_c2.hex_25.Thm_GlobalTheory_ShFam_Pad_HTBound_Rep_map_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.PerfdLat GlobalTheory.Published
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.LatDescent
namespace GlobalTheory.PerfdLat.LatDescent
theorem _root_.solution (A : Type) [CommRing A] (f a : A) (y : AdicCompletion (Ideal.span {f}) A)
    (h : algebraMap A _ a = algebraMap A _ f * y) : ∃ b, a = f * b := by
  have h1 := congrArg (AdicCompletion.evalₐ (Ideal.span {f}) 1) h
  have hf : Ideal.Quotient.mk (Ideal.span {f} ^ 1) f = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (by rw [pow_one]; exact Ideal.mem_span_singleton_self f)
  rw [map_mul, AlgHom.commutes, AlgHom.commutes, Ideal.Quotient.algebraMap_eq, hf, zero_mul,
    Ideal.Quotient.eq_zero_iff_mem, pow_one, Ideal.mem_span_singleton'] at h1
  obtain ⟨b, hb⟩ := h1
  exact ⟨b, by rw [← hb, mul_comm]⟩
end GlobalTheory.PerfdLat.LatDescent
