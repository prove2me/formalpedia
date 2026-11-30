-- Prove2me | solution 1 for GlobalTheory.HermGauss.gauss_sum_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:33:06.539239+00:00
-- url     : https://prove2.me/submissions/e50d3ddb-9a1c-4a63-9c15-7e3d1f2bf8ae

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdxEqRelIndex
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinsumNormNeg
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceOneIntegerConjDiffPrimeTo
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrameEmbeddingUniqueFixedStatement
import Definitions.hex_ce.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormCmPrimeInertPrimeSignStatement
import Definitions.hex_3b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumCompSurjective
import Definitions.hex_2f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardMulCardOrth
import Theorems.hex_07.hex_f2.Thm_GlobalTheory_HermGauss_gauss_sign
import Theorems.hex_b8.hex_00.Thm_Formalism_BasicNotions_Host_exists_trace_one
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_3a.hex_01.Thm_Formalism_Q3_sgn_one
import Theorems.hex_18.hex_ca.Thm_GlobalTheory_InertParity_sgn_mul
import Theorems.hex_ff.hex_19.Thm_GlobalTheory_InertParity_sgn_mul_self
import Theorems.hex_22.hex_8f.Thm_GlobalTheory_InertParity_sgn_one
import Theorems.hex_85.hex_61.Thm_GlobalTheory_InertSign_sgO_sgO
import Theorems.hex_76.hex_7f.Thm_GlobalTheory_T_absNorm_cmPrime_inertPrime_sign
import Theorems.hex_39.hex_1a.Thm_GlobalTheory_T_finite_module_sign_eq_neg_one_pow_length
import Theorems.hex_ec.hex_59.Thm_GlobalTheory_TraceOne_exists_trace_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.RatEqui GlobalTheory.InertParity
open scoped BigOperators Pointwise
open GlobalTheory GlobalTheory.HermGauss
namespace GlobalTheory.HermGauss
theorem _root_.solution : ∀ (D : D7) (M : Type) [AddCommGroup M] [Module (𝓞 D.host.E) M] [Finite M] (φ : M → ℂ) (β : M → M → ℂ), (∀ x, φ x ≠ 0) → (∀ x y, φ (x + y) = φ x * φ y * β x y) → (∀ x x' y, β (x + x') y = β x y * β x' y) → (∀ (a : 𝓞 D.host.E) x y, β (a • x) y = β x (GlobalTheory.InertSign.sgO D a • y)) → (∀ x, (∀ y, β x y = 1) → x = 0) → (∀ x, ∃ χ : 𝓞 D.host.E → ℂ, (∀ a b, χ (a + b) = χ a * χ b) ∧ ∀ a, φ (a • x) = χ (a * GlobalTheory.InertSign.sgO D a)) → ∃ r : ℝ, 0 < r ∧ ∑ᶠ x, φ x = sgn D (Nat.card M) * (r : ℂ) := by
  intro D M _ _ _ φ β h0 h1 h2 h3 h4 h5
  obtain ⟨w, hw, -⟩ := GlobalTheory.TraceOne.exists_trace_one D 2 Nat.prime_two
  refine gauss_sign (GlobalTheory.InertSign.sgO D) (GlobalTheory.InertSign.sgO_sgO D) hw (sgn D) sgn_one sgn_mul_self
    (fun A B _ _ _ _ _ _ => sgn_mul (GlobalTheory.T.finite_module_sign_eq_neg_one_pow_length D A).1 (GlobalTheory.T.finite_module_sign_eq_neg_one_pow_length D B).1 Nat.card_pos.ne'
      Nat.card_pos.ne') (fun P hP hst => ?_) _ M φ β rfl ⟨h0, h1, h2, h3, h4, h5⟩
  have hfix : D.host.conj • P = P := by
    apply le_antisymm
    · exact Ideal.map_le_iff_le_comap.2 fun a ha => hst a ha
    · intro a ha
      have := Ideal.mem_map_of_mem (GlobalTheory.InertSign.sgO D) (hst a ha)
      rwa [GlobalTheory.InertSign.sgO_sgO] at this
  obtain ⟨hs, q, -, hq, -, -, hqP, -⟩ := (GlobalTheory.T.absNorm_cmPrime_inertPrime_sign D P hP).2.1 hfix
  obtain ⟨v, -, hv⟩ := GlobalTheory.TraceOne.exists_trace_one D q hq
  refine ⟨?_, v, hv P hP.isPrime hqP⟩
  rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hs
end GlobalTheory.HermGauss
