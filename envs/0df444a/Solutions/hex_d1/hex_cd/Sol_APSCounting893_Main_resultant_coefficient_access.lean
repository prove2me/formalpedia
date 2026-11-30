-- Prove2me | solution 1 for APSCounting893.Main.resultant_coefficient_access
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T06:11:54.65501+00:00
-- url     : https://prove2.me/submissions/906caab4-8660-4538-9b11-af5e50bca508
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_11.hex_03.Def_APSCounting893_Main_PackedCoefficientRepresentations
import Theorems.hex_0d.hex_a2.Thm_APSCounting893_Main_packed_coefficient_representation_bits
import Theorems.hex_ef.hex_96.Thm_APSCounting893_Main_sampled_coefficient_language_restriction
import Theorems.hex_5e.hex_1e.Thm_APSCounting893_Main_sampled_resultant_degree_bound
import Theorems.hex_35.hex_43.Thm_APSCounting893_Main_sampled_resultant_total_coefficient_representation
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma sampled_representation_circuit_height (rho : CoefficientRepresentation 3) (C D : ℕ)
    (hHeight : ∀ (x : Word) (e : Fin 4 →₀ ℕ),
      (rho x e).1.natAbs.bits.length ≤ 2^polyBound C D x.length ∧
      (rho x e).2.bits.length ≤ 2^polyBound C D x.length) :
    ∀ a b : ℕ,∃ c d : ℕ,∀ (I : ReducedCircuit) (theta : SampleTuple I),
      (encodeList encodeInt (List.ofFn theta)).length ≤ polyBound a b I.C.encode.length →
      (sampledResultant I theta).totalDegree ≤ 2^polyBound c d I.C.encode.length ∧
      ∀ e : Fin 4 →₀ ℕ,
        (rho (encodeSample I theta) e).1.natAbs.bits.length ≤ 2^polyBound c d I.C.encode.length ∧
        (rho (encodeSample I theta) e).2.bits.length ≤ 2^polyBound c d I.C.encode.length := by
  intro a b
  refine ⟨C*(a+1)^D+32,max ((b+1)*D) 2,?_⟩
  intro I theta hSample
  let L:=I.C.encode.length
  let x:=encodeSample I theta
  have hPowB : (L+1)^b ≤ (L+1)^(b+1):=Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
  have hPowLinear : L+1 ≤ (L+1)^(b+1):=by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ L+1) (by omega : 1 ≤ b+1)
  have hLength : x.length+1 ≤ (a+1)*(L+1)^(b+1):=by
    change (I.C.encode++encodeList encodeInt (List.ofFn theta)).length+1 ≤ _
    simp only [List.length_append]
    change (encodeList encodeInt (List.ofFn theta)).length ≤ a*(L+1)^b at hSample
    nlinarith [Nat.mul_le_mul_left a hPowB]
  have hClock : polyBound C D x.length ≤ polyBound (C*(a+1)^D) ((b+1)*D) L:=by
    have hh:=Nat.pow_le_pow_left hLength D
    rw [mul_pow,←pow_mul] at hh
    unfold polyBound
    nlinarith
  have hClockWide : polyBound C D x.length ≤
      polyBound (C*(a+1)^D+32) (max ((b+1)*D) 2) L:=
    hClock.trans (Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
  have hDegreeClock : polyBound 32 2 L ≤ polyBound (C*(a+1)^D+32) (max ((b+1)*D) 2) L:=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  constructor
  · exact ((sampled_resultant_degree_bound I theta).1.trans (sampled_resultant_degree_bound I theta).2).trans
      (Nat.pow_le_pow_right (by decide) hDegreeClock)
  · intro e
    exact ⟨(hHeight x e).1.trans (Nat.pow_le_pow_right (by decide) hClockWide),
      (hHeight x e).2.trans (Nat.pow_le_pow_right (by decide) hClockWide)⟩
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
lemma resultant_coefficient_access_reduction_proof :
    ∃ rho : (I : ReducedCircuit) → SampleTuple I → (Fin 4 →₀ ℕ) → ℤ × ℕ,
      InCountingHierarchy (SampledCoefficientBitLanguage rho) ∧
      (∀ (I : ReducedCircuit) (theta : SampleTuple I) (e : Fin 4 →₀ ℕ),
        0 < (rho I theta e).2 ∧ (sampledResultant I theta).coeff e =
          ((rho I theta e).1 : ℂ) / ((rho I theta e).2 : ℂ)) ∧
      ∀ a b : ℕ, ∃ c d : ℕ, ∀ (I : ReducedCircuit) (theta : SampleTuple I),
        (encodeList encodeInt (List.ofFn theta)).length ≤ polyBound a b I.C.encode.length →
        (sampledResultant I theta).totalDegree ≤ 2 ^ polyBound c d I.C.encode.length ∧
        ∀ e : Fin 4 →₀ ℕ,
          (rho I theta e).1.natAbs.bits.length ≤ 2 ^ polyBound c d I.C.encode.length ∧
          (rho I theta e).2.bits.length ≤ 2 ^ polyBound c d I.C.encode.length := by
  obtain ⟨G,node,c,d,C,D,hBits,hHeight,hPositive,hNode,hDen,hValue,hRepresentationHeight⟩:=
    sampled_resultant_total_coefficient_representation
  let rho:=packedCoefficientRepresentation G node sampledResultantCoefficientRadix
  have hGlobalBits : InCountingHierarchy (CoefficientBitLanguage rho):=
    ⟨497883,packed_coefficient_representation_bits G node 497866 c d hBits hHeight hNode⟩
  refine ⟨fun I theta e=>rho (encodeSample I theta) e,
    sampled_coefficient_language_restriction rho hGlobalBits,?_,?_⟩
  · intro I theta e
    exact ⟨hDen _ _,hValue I theta e⟩
  · exact sampled_representation_circuit_height rho C D hRepresentationHeight
end APSCounting893.Main
end Component_1

open APSCounting893.Main
theorem solution :
    ∃ rho : (I : ReducedCircuit) → SampleTuple I → (Fin 4 →₀ ℕ) → ℤ × ℕ,
      InCountingHierarchy (SampledCoefficientBitLanguage rho) ∧
      (∀ (I : ReducedCircuit) (theta : SampleTuple I) (e : Fin 4 →₀ ℕ),
        0 < (rho I theta e).2 ∧ (sampledResultant I theta).coeff e =
          ((rho I theta e).1 : ℂ) / ((rho I theta e).2 : ℂ)) ∧
      ∀ a b : ℕ, ∃ c d : ℕ, ∀ (I : ReducedCircuit) (theta : SampleTuple I),
        (encodeList encodeInt (List.ofFn theta)).length ≤ polyBound a b I.C.encode.length →
        (sampledResultant I theta).totalDegree ≤ 2 ^ polyBound c d I.C.encode.length ∧
        ∀ e : Fin 4 →₀ ℕ,
          (rho I theta e).1.natAbs.bits.length ≤ 2 ^ polyBound c d I.C.encode.length ∧
          (rho I theta e).2.bits.length ≤ 2 ^ polyBound c d I.C.encode.length := by
  exact resultant_coefficient_access_reduction_proof
