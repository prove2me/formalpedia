-- Prove2me | Theorems.hex_34.hex_a1.Thm_GlobalTheory_OrbFinAf_repr_mul_mem
-- name    : GlobalTheory.OrbFinAf.repr_mul_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:09:20.944025+00:00
-- url     : https://prove2.me/theorems/34a11f3e-b8fd-574a-8d93-1188e0c0abb0
-- title:
--   Orb Fin Af: repr mul mem
-- statement:
--   The Orb Fin Af construction uses the repr mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralUnitaryPointsAtPlaceMulMem.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralUnitaryPointsAtPlaceMulMem.lean#L15-L27

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_f8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralUnitaryPointsAtPlaceMulMem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
open scoped RestrictedProduct
open GlobalTheory GlobalTheory.OrbFinAf
variable {C : Type} [Ring C] [Algebra ℚ C] {ι : Type} [Fintype ι] (b : Module.Basis ι ℚ C)
  {R : Type} [CommRing R] [Algebra ℚ R] (S : Subring R)

theorem GlobalTheory.OrbFinAf.repr_mul_mem (hc : ∀ i j k, algebraMap ℚ R (b.repr (b i * b j) k) ∈ S)
    {y y' : R ⊗[ℚ] C} (hy : ∀ i, (Algebra.TensorProduct.basis R b).repr y i ∈ S)
    (hy' : ∀ i, (Algebra.TensorProduct.basis R b).repr y' i ∈ S) (k : ι) :
    (Algebra.TensorProduct.basis R b).repr (y * y') k ∈ S := by sorry
