-- Prove2me | solution 1 for GlobalTheory.ConjCurve.coprime_absNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:41:46.278963+00:00
-- url     : https://prove2.me/submissions/d33c2d01-0318-4a13-a567-37af091ffbd1

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_7d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutesStatement
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatumStatement
import Definitions.hex_90.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionaryStatement
import Definitions.hex_6d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPointsStatement
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ConjCurve
namespace GlobalTheory.ConjCurve
theorem _root_.solution {K : Type*} [Field K] [NumberField K] (B : Ideal (𝓞 K)) (hB : B ≠ ⊥) (N : ℕ)
    (h : Ideal.span {(N : 𝓞 K)} ⊔ B = ⊤) : Nat.Coprime (Ideal.absNorm B) N := by
  apply Nat.Coprime.symm
  apply Nat.coprime_of_dvd
  intro p hp hpN hpB
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Finite (𝓞 K ⧸ B) := Ideal.finiteQuotientOfFreeOfNeBot B hB
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hpB
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 K ⧸ B) p hpB
  have hN : N • x = 0 := by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hx]; exact hpN
  have h1 : (1 : 𝓞 K) ∈ Ideal.span {(N : 𝓞 K)} ⊔ B := by rw [h]; trivial
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h1
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  have h2 : Ideal.Quotient.mk B u * (N : 𝓞 K ⧸ B) = 1 := by
    have := congrArg (Ideal.Quotient.mk B) hyz
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hz, add_zero, map_mul, map_natCast, map_one] at this
    exact this
  have hx0 : x = 0 := by
    rw [← one_mul x, ← h2, mul_assoc, ← nsmul_eq_mul, hN, mul_zero]
  rw [hx0, addOrderOf_zero] at hx
  exact hp.one_lt.ne hx
end GlobalTheory.ConjCurve
