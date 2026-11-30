-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PtDx.fund_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:46:07.959823+00:00
-- url     : https://prove2.me/submissions/6a208f6a-d8e8-44be-b99e-f8e97dfec550

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_1f.hex_6d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemFlagSubIff
import Definitions.hex_a9.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemFirstLatticeIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PtDx
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
variable {o C : Type} [CommRing o] [Field C] [Algebra o C] (RC : Subalgebra o C)
  {F : Type} [Field F] {n : ℕ}
variable {Sg : Type} {r s : Sg → ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Num.PtDx
theorem _root_.solution (p : ℕ) [hp : Fact p.Prime] (σ : MulChar F RC) (hσ : IsFund p σ) (k : ℕ) :
    IsFund p (σ ^ p ^ k) := by
  intro a b
  have hq : p ^ k ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  rw [MulChar.pow_apply' _ hq, MulChar.pow_apply' _ hq, MulChar.pow_apply' _ hq]
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (hσ a b)
  have e : σ (a + b) = (σ a + σ b) + (p : RC) * t := by rw [mul_comm, ht]; ring
  obtain ⟨r1, h1⟩ := exists_add_pow_prime_pow_eq hp.out (σ a + σ b) ((p : RC) * t) k
  obtain ⟨r2, h2⟩ := exists_add_pow_prime_pow_eq hp.out (σ a) (σ b) k
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hq
  rw [e, h1, h2]
  refine Ideal.mem_span_singleton'.2
    ⟨((p : RC) * t) ^ m * t + (σ a + σ b) * ((p : RC) * t) * r1 + σ a * σ b * r2, ?_⟩
  rw [hm, pow_succ ((p : RC) * t) m]
  ring
end GlobalTheory.CompanionTheory.Ar.Num.PtDx
