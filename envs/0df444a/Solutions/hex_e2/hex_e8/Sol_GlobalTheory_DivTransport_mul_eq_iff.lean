-- Prove2me | solution 1 for GlobalTheory.DivTransport.mul_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:19:30.358487+00:00
-- url     : https://prove2.me/submissions/351a75ae-be4b-4766-9004-ae7516fd3a93

import Mathlib
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_08.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicUnitarySupportedAtFinitePlaceEqLocalUnitar
import Definitions.hex_bb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalMatrixDoubleCosetOfElementaryDivisors
import Definitions.hex_d1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivGOfLocalIsometry
import Theorems.hex_dd.hex_56.Thm_GlobalTheory_DivTransport_evVec_mul
import Theorems.hex_6c.hex_53.Thm_GlobalTheory_PlaceComp_evF_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField GlobalTheory.PlaceComp
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DivTransport
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.DivTransport
theorem _root_.solution {n : Type} {v : HeightOneSpectrum (𝓞 F)} {ε : Af F ⊗[F] E}
    (hε : ∀ w, w ≠ v → evF E w ε = 0) (x x' : n → Af F ⊗[F] E) :
    ((fun a => ε * x a) = fun a => ε * x' a) ↔ evF E v ε • evVec v x = evF E v ε • evVec v x' := by
  rw [← evVec_mul, ← evVec_mul]
  refine ⟨fun h => by rw [h], fun h => funext fun a => evF_ext fun w => ?_⟩
  by_cases hw : w = v
  · subst hw; exact congrFun h a
  · rw [map_mul, map_mul, hε w hw, zero_mul, zero_mul]
end GlobalTheory.DivTransport
