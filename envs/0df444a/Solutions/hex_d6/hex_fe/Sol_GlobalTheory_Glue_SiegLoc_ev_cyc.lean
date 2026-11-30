-- Prove2me | solution 1 for GlobalTheory.Glue.SiegLoc.ev_cyc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:27:24.709819+00:00
-- url     : https://prove2.me/submissions/b277c0ad-3790-45ba-ae8a-4fe10e348cb1

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_26.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOnZetaPowMulQPow
import Definitions.hex_7b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsDlog
import Definitions.hex_e6.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDlogCoef
import Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerLevelEmbeddingInjectiveRangeAdjoinRootsStatement
import Definitions.hex_f5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntPrimeDivRootOfUnitySubOnePowStatement
import Definitions.hex_b4.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesAndDerivUniqueOfCoefficientsStatement
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnitStatement
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype
import Definitions.hex_45.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgZpOfPow
import Definitions.hex_c2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogCoordsUnitValueTwoVariableIntegralExpansion
import Theorems.hex_2d.hex_59.Thm_GlobalTheory_Glue_SiegLoc_ofInt_coeff
import Theorems.hex_be.hex_87.Thm_GlobalTheory_Glue_EvInj_zp_eq
import Theorems.hex_d4.hex_89.Thm_GlobalTheory_Glue_EvRing_ev_of_fintype
import Theorems.hex_37.hex_4a.Thm_GlobalTheory_Glue_EvRing_zp_eq
import Theorems.hex_3a.hex_e4.Thm_GlobalTheory_Glue_EvTwist_isAlgZp_of_pow
import Theorems.hex_a4.hex_47.Thm_GlobalTheory_Glue_EvTwist_isInt_of_pow
import Theorems.hex_ce.hex_8d.Thm_GlobalTheory_KumDlog_IsDer_adjoin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.SiegLoc
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.Glue.SiegLoc
theorem _root_.solution (T : GlobalTheory.K5.Tower p Ω) (L : ℕ) (ψ : O0 p →+* Ω) (c : ℤ → Ω) (h0 : ∀ r : ℤ, r < 0 → c r = 0)
    (hc : ∀ r : ℤ, c r ∈ Subring.closure {T.ζ L}) : ∃ z z', Ev ψ c z z' := by
  have hN : 0 < p ^ L := pow_pos hp.out.pos L
  have hζ : T.ζ L ^ p ^ L = 1 := (T.prim L).pow_eq_one
  have key : ∀ r : ℤ, ∃ n : Fin (p ^ L) → ℤ, c r = ∑ m : Fin (p ^ L), T.ζ L ^ (m : ℕ) * (n m : Ω) ∧ (r < 0 → n = 0) := by
    intro r
    by_cases hr : r < 0
    · exact ⟨0, by simp [h0 r hr], fun _ => rfl⟩
    · have h1 : c r ∈ Algebra.adjoin ℤ {T.ζ L} :=
        (Subring.closure_le (t := (Algebra.adjoin ℤ {T.ζ L}).toSubring)).2 Algebra.subset_adjoin (hc r)
      rw [Algebra.adjoin_singleton_eq_range_aeval] at h1
      obtain ⟨f, hf⟩ := h1
      have hm : (Polynomial.X ^ (p ^ L) - Polynomial.C 1 : Polynomial ℤ).Monic := Polynomial.monic_X_pow_sub_C _ hN.ne'
      have hd : (f %ₘ (Polynomial.X ^ (p ^ L) - Polynomial.C 1)).natDegree < p ^ L := by
        have := Polynomial.natDegree_modByMonic_lt f hm (by
          intro h
          have := congrArg Polynomial.natDegree h
          rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_one] at this
          exact hN.ne' this)
        rwa [Polynomial.natDegree_X_pow_sub_C] at this
      refine ⟨fun m => (f %ₘ (Polynomial.X ^ (p ^ L) - Polynomial.C 1)).coeff m, ?_, fun h => absurd h hr⟩
      have e : Polynomial.aeval (T.ζ L) (f %ₘ (Polynomial.X ^ (p ^ L) - Polynomial.C 1)) = Polynomial.aeval (T.ζ L) f := by
        conv_rhs => rw [← Polynomial.modByMonic_add_div f (Polynomial.X ^ (p ^ L) - Polynomial.C 1)]
        simp [hζ]
      rw [← hf]
      show Polynomial.aeval (T.ζ L) f = _
      rw [← e, Polynomial.aeval_eq_sum_range' hd, Finset.sum_range]
      exact Finset.sum_congr rfl fun m _ => by rw [zsmul_eq_mul, mul_comm]
  choose n hn hn0 using key
  have hz : ∀ i : ℕ, (T.ζ L ^ i) ^ p ^ L = 1 := fun i => by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  refine ⟨_, _, EvRing.ev_of_fintype ψ c _ _ (fun m : Fin (p ^ L) => T.ζ L ^ (m : ℕ))
    (fun m => ofInt (fun r => n r m) 0 fun r hr => by rw [hn0 r hr]; rfl)
    (fun m => ⟨EvTwist.isInt_of_pow hN (hz _), EvTwist.isAlgZp_of_pow hN (hz _)⟩) (fun r => ?_) rfl rfl⟩
  rw [hn r]
  exact Finset.sum_congr rfl fun m _ => by rw [ofInt_coeff, EvRing.zp_eq, map_intCast]
end GlobalTheory.Glue.SiegLoc
