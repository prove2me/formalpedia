-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.linear_coeff_subst_chain_rule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:55:50.443284+00:00
-- url     : https://prove2.me/submissions/5de059f2-0191-4979-80ef-f3ea4d3e7ab8

import Definitions.hex_24.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValCr
import Definitions.hex_18.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_LinearCoeffSubstChainRule
import Theorems.hex_25.hex_f9.Thm_Formalism_L2_FormalSeriesBounds_VP_linear_coeff_eq_coeff_single
import Theorems.hex_ff.hex_a4.Thm_Formalism_BaseCaseIdentities_HasWt_zero
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_e7.hex_a2.Thm_Formalism_L2_FormalSeriesBounds_EqOn_prod
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_5f.hex_fe.Thm_Formalism_L2_FormalSeriesBounds_IsIU_prod
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_99.hex_6e.Thm_Formalism_L2_FormalSeriesBounds_VP_GoodPt_zero
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {τ τ' : Type}
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution {σ : Type} [Fintype σ] {A : σ → MvPowerSeries τ C}
    (hA : ∀ s, MvPowerSeries.constantCoeff (A s) = 0) (f : MvPowerSeries σ C) (j : τ) :
    lin1 (MvPowerSeries.subst A f) j = ∑ k, lin1 (A k) j * lin1 f k := by
  have hs : MvPowerSeries.HasSubst A := by
    first
      | exact MvPowerSeries.hasSubst_of_constantCoeff_zero hA
      | exact MvPowerSeries.HasSubst.of_constantCoeff_zero hA
      | exact MvPowerSeries.hasSubst_of_constantCoeff_nilpotent (fun s => by rw [hA s]; exact IsNilpotent.zero)

  have hmul : ∀ P R : MvPowerSeries τ C, MvPowerSeries.constantCoeff P = 0 →
      MvPowerSeries.constantCoeff R = 0 → MvPowerSeries.coeff (Finsupp.single j 1) (P * R) = 0 := by
    intro P R hP hR
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    first
      | rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      | rw [Finset.mem_antidiagonal] at hab
      | simp only [Finset.mem_antidiagonal] at hab
    by_cases ha : ab.1 = 0
    · rw [ha, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hP, zero_mul]
    · have hb : ab.2 = 0 := by
        obtain ⟨i, hi⟩ : ∃ i, ab.1 i ≠ 0 := by
          by_contra h
          push_neg at h
          exact ha (Finsupp.ext h)
        have hij : i = j := by
          by_contra hne
          have := congrArg (fun d => d i) hab
          simp only [Finsupp.add_apply, Finsupp.single_apply, Ne.symm hne, if_false] at this
          omega
        subst hij
        ext t
        have := congrArg (fun d => d t) hab
        by_cases ht : t = i
        · subst ht
          simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
          simp only [Finsupp.coe_zero, Pi.zero_apply]
          omega
        · simp only [Finsupp.add_apply, Finsupp.single_apply, Ne.symm ht, if_false] at this
          simp only [Finsupp.coe_zero, Pi.zero_apply]
          omega
      rw [hb, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hR, mul_zero]

  have hpow : ∀ (a : σ) (b : ℕ), b ≠ 0 → MvPowerSeries.constantCoeff (A a ^ b) = 0 := by
    intro a b hb
    rw [map_pow, hA a, zero_pow hb]
  have hprod : ∀ d : σ →₀ ℕ, d ≠ 0 → MvPowerSeries.constantCoeff (d.prod fun s e => A s ^ e) = 0 ∧
      ((∀ k, d ≠ Finsupp.single k 1) →
        MvPowerSeries.coeff (Finsupp.single j 1) (d.prod fun s e => A s ^ e) = 0) := by
    intro d
    refine Finsupp.induction d ?_ ?_
    · intro h
      exact absurd rfl h
    · intro a b g hag hb ih _
      have hP : (Finsupp.single a b + g).prod (fun s e => A s ^ e) = A a ^ b * g.prod (fun s e => A s ^ e) := by
        rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
          show (Finsupp.single a b).prod (fun s e => A s ^ e) = A a ^ b from Finsupp.prod_single_index (pow_zero _)]
      rw [hP]
      refine ⟨by rw [map_mul, hpow a b hb, zero_mul], fun hnot => ?_⟩
      by_cases hg : g = 0
      · subst hg
        rw [Finsupp.prod_zero_index, mul_one]
        have hb1 : b ≠ 1 := by
          intro h1
          subst h1
          exact hnot a (add_zero _)
        obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
        rw [pow_succ]
        exact hmul _ _ (hpow a c (by omega)) (hA a)
      · exact hmul _ _ (hpow a b hb) (ih hg).1
  rw [linear_coeff_eq_coeff_single, MvPowerSeries.coeff_subst hs]
  have hsupp : (Function.support fun d : σ →₀ ℕ => MvPowerSeries.coeff d f •
      MvPowerSeries.coeff (Finsupp.single j 1) (d.prod fun s e => A s ^ e)) ⊆
      ↑(Finset.univ.image fun k : σ => Finsupp.single k 1) := by
    intro d hd
    rw [Function.mem_support] at hd
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    by_contra hne
    push_neg at hne
    apply hd
    by_cases h0 : d = 0
    · subst h0
      rw [Finsupp.prod_zero_index, MvPowerSeries.coeff_one, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero),
        smul_zero]
    · rw [(hprod d h0).2 (fun k h => hne k h.symm), smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp,
    Finset.sum_image (fun k _ l _ h => Finsupp.single_left_injective one_ne_zero h)]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [show (Finsupp.single k 1).prod (fun s e => A s ^ e) = A k ^ 1 from Finsupp.prod_single_index (pow_zero _),
    pow_one, smul_eq_mul, linear_coeff_eq_coeff_single, linear_coeff_eq_coeff_single, mul_comm]
end Formalism.L2.FormalSeriesBounds.VP
