-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FixInj.coeff_zero_eq_zero_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:52:20.875225+00:00
-- url     : https://prove2.me/submissions/af0cdeba-07f1-4942-9b9b-e8bc5ce4eea8

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_2a.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentSumInjective
import Theorems.hex_e0.hex_e8.Thm_CrystallineSemistableComparison_PAlg_l_mul_eq_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FixInj
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.FixInj
theorem _root_.solution (A : PAlg l) :
    ∀ (n : ℕ) (d : ℤ) (x : A.W), ¬ ((l : ℤ) ^ n ∣ d) →
      (d : A.W) * x ∈ Ideal.span {(l : A.W) ^ n} → x.coeff 0 = 0 := by
  intro n
  induction n with
  | zero => intro d x h; exact absurd (by simp) h
  | succ n ih =>
    intro d x hd hx
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hx
    by_cases hl : (l : ℤ) ∣ d
    · obtain ⟨d', rfl⟩ := hl
      refine ih d' x (fun h => hd ?_) ?_
      · rw [pow_succ']; exact mul_dvd_mul_left _ h
      · refine Ideal.mem_span_singleton'.2 ⟨y, ?_⟩
        have h0 : (l : A.W) * (y * (l : A.W) ^ n - (d' : A.W) * x) = 0 := by
          push_cast at hy
          linear_combination hy
        exact sub_eq_zero.1 (A.l_mul_eq_zero h0)
    · have hc : (d : A.A) * x.coeff 0 = 0 := by
        have h1 := congrArg (WittVector.constantCoeff : A.W →+* A.A) hy
        rw [map_mul, map_mul, map_pow, map_natCast, map_intCast, A.natCast_l,
          zero_pow (Nat.succ_ne_zero n), mul_zero, WittVector.constantCoeff_apply] at h1
        exact h1.symm
      have hcop : IsCoprime d (l : ℤ) :=
        (((Nat.prime_iff_prime_int.1 (Fact.out : l.Prime)).coprime_iff_not_dvd).2 hl).symm
      obtain ⟨u, v, huv⟩ := hcop
      have h2 : (u : A.A) * (d : A.A) + (v : A.A) * (l : A.A) = 1 := by
        have := congrArg (Int.cast : ℤ → A.A) huv
        push_cast at this
        exact this
      rw [A.natCast_l, mul_zero, add_zero] at h2
      calc x.coeff 0 = ((u : A.A) * (d : A.A)) * x.coeff 0 := by rw [h2, one_mul]
        _ = (u : A.A) * ((d : A.A) * x.coeff 0) := mul_assoc _ _ _
        _ = 0 := by rw [hc, mul_zero]
end GlobalTheory.CompanionTheory.FixInj
