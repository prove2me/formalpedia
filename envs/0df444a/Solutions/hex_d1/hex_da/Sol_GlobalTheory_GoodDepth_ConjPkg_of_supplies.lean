-- Prove2me | solution 1 for GlobalTheory.GoodDepth.ConjPkg.of_supplies
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:14:49.718883+00:00
-- url     : https://prove2.me/submissions/f2628ea1-6842-477f-8905-1328d51a5188

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_09.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OddLevelBlockBoundAttainedStatement
import Definitions.hex_c4.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CharacterBlocksAttainBound
import Definitions.hex_0e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MonomialBlockSupplyBothTypingsStatement
import Definitions.hex_c6.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ComplexConjFrobeniusDepthContentBoundProof
import Theorems.hex_59.hex_e0.Thm_GlobalTheory_GoodDepth_ConjPkg_exists_good
import Theorems.hex_4a.hex_00.Thm_GlobalTheory_GoodDepth_ConjPkg_one_le_log
import Theorems.hex_9a.hex_65.Thm_GlobalTheory_GoodDepth_ConjPkg_place_bound
import Theorems.hex_54.hex_f2.Thm_GlobalTheory_GoodDepth_ConjPkg_additive_bound
import Theorems.hex_60.hex_fd.Thm_GlobalTheory_GoodDepth_ConjPkg_thl_nonneg
import Theorems.hex_57.hex_46.Thm_GlobalTheory_GoodDepth_ConjPkg_rk_alt
import Theorems.hex_ef.hex_50.Thm_GlobalTheory_GoodDepth_ConjPkg_val_le
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_66.hex_bd.Thm_Formalism_LatticeIndexTer_one_le_log
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_7b.hex_5e.Thm_GlobalTheory_RowLaw_AddCurve_sum_const
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral
open scoped BigOperators
open GlobalTheory GlobalTheory.GoodDepth GlobalTheory.GoodDepth.ConjPkg
namespace GlobalTheory.GoodDepth.ConjPkg
theorem _root_.solution (hB : RF.BiSupply) (hC : RF.CHSupply) (hM : RF.MONSupply) : PhiCBd := by
  intro C1 hC1
  refine ⟨900 + 7 * C1, by linarith, fun P l hP hp hl Pk => ?_⟩
  have hk : 4 ≤ P.k := by have := hP.mk_le; have := hP.m_pos; omega
  have hG : ∀ z, RF.Windows (S0 l 1 (P.k - 1)) {y | (RF.GlobalTheory.bi 0 0 1 y).Attains (Pk.R.X z) (Pk.R.F z)
      (RF.blockBd l (P.k - 1) P.m 1 y)} := by
    intro z
    have := hB Pk.R.C Pk.R.V 2 (Pk.R.I z) (Pk.R.J z) (Pk.R.X z) (Pk.R.F z) (Pk.alt z) (by rw [Pk.R.hVl]; exact hl)
      (by rw [(Pk.R.hn z).1]; omega) 0 0 (rk_alt _ (Pk.alt z)).1 1 odd_one (by norm_num)
    rwa [(Pk.R.hn z).1, (Pk.R.hn z).2, Pk.R.hVl] at this
  choose y u hW hy hu using fun z => exists_good l _ (Pk.W z) _ (hG z)
  have h1 := val_le hC hM C1 P l hP hl Pk y u hW hy
  have hD := Pk.deg
  generalize Pk.T = T at *
  generalize Pk.ν = ν at *
  generalize Pk.rest = rest at *
  generalize Pk.W = W at *
  clear hG hy
  obtain ⟨n, hn⟩ : ∃ n, P.k = n + 1 := ⟨P.k - 1, by omega⟩
  have hn3 : 3 ≤ n := by omega
  have hn1 : P.k - 1 = n := by omega
  have hkr : (P.k : ℝ) = n + 1 := by exact_mod_cast hn
  have hl' : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hmn : (P.m : ℝ) ≤ n := by have := hP.mk_le; exact_mod_cast (by omega : P.m ≤ n)
  rw [hn1] at h1 hu
  have hT : 0 < T := by linarith [hD.T_one]
  have hSE := hP.SE_nonneg
  have hl2 : (0 : ℝ) < (l : ℝ) ^ 2 - 1 := by nlinarith
  have hrho : 0 ≤ Formalism.IncomingBounds.rho l := by
    unfold Formalism.IncomingBounds.rho; positivity
  have hrho' : Formalism.IncomingBounds.rho l ≤ 1 / l := by
    unfold Formalism.IncomingBounds.rho
    apply one_div_le_one_div_of_le (by linarith); nlinarith
  set L := Real.log ((n : ℝ) + 1) with hLdef
  have hL : 1 ≤ L := one_le_log _ (by linarith)
  have h2 : ∀ z, T * (RF.blockBd l n P.m 1 (y z) + RF.chBd l n P.m (u z)) ≤
      Formalism.IncomingBounds.rho l * (n * P.w z) + 4 * P.m * P.w z / l + 5 * C1 * ((n + 1) * P.SE / l) +
        T * (900 * ((n : ℝ) ^ 3 * L)) := by
    intro z
    have a1 := place_bound l n P.m _ (y z) (u z) hl (by omega) (hu z)
    rw [← hW z] at a1
    have a2 := additive_bound l n hl hn3
    have a3 := hD.TW_hi z
    have a4 : 0 ≤ Formalism.IncomingBounds.rho l * n + 4 * P.m / l := by positivity
    have a5 : Formalism.IncomingBounds.rho l * n + 4 * P.m / l ≤ 5 * (n + 1) / l := by
      have b1 : Formalism.IncomingBounds.rho l * n ≤ 1 / l * (n + 1) := by gcongr; linarith
      have b2 : (4 : ℝ) * P.m / l ≤ 4 * (n + 1) / l := by gcongr; linarith
      calc _ ≤ 1 / l * (n + 1) + 4 * ((n : ℝ) + 1) / l := add_le_add b1 b2
        _ = _ := by ring
    have a6 := mul_le_mul_of_nonneg_right a5 (mul_nonneg hC1 hSE)
    calc _ ≤ T * (Formalism.IncomingBounds.rho l * n * (W z : ℝ) + 4 * P.m * (W z : ℝ) / l + 900 * ((n : ℝ) ^ 3 * L)) :=
          mul_le_mul_of_nonneg_left (by linarith) hT.le
      _ = (Formalism.IncomingBounds.rho l * n + 4 * P.m / l) * (T * W z) + T * (900 * ((n : ℝ) ^ 3 * L)) := by ring
      _ ≤ (Formalism.IncomingBounds.rho l * n + 4 * P.m / l) * (P.w z + C1 * P.SE) + T * (900 * ((n : ℝ) ^ 3 * L)) := by
          gcongr
      _ = Formalism.IncomingBounds.rho l * (n * P.w z) + 4 * P.m * P.w z / l + (Formalism.IncomingBounds.rho l * n + 4 * P.m / l) * (C1 * P.SE) +
          T * (900 * ((n : ℝ) ^ 3 * L)) := by ring
      _ ≤ Formalism.IncomingBounds.rho l * (n * P.w z) + 4 * P.m * P.w z / l + (5 * (n + 1) / l) * (C1 * P.SE) +
          T * (900 * ((n : ℝ) ^ 3 * L)) := by linarith
      _ = _ := by ring
  have h3 : T * ∑ z, (RF.blockBd l n P.m 1 (y z) + RF.chBd l n P.m (u z)) ≤
      n * (∑ z, P.w z) / ((l : ℝ) ^ 2 - 1) + 4 * (P.m * (∑ z, P.w z) / l) + 5 * C1 * (P.f * (n + 1) * P.SE / l) +
        900 * (T * P.f * (n : ℝ) ^ 3 * L) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun z _ => h2 z).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, hP.card, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum,
      nsmul_eq_mul, nsmul_eq_mul]
    unfold Formalism.IncomingBounds.rho
    ring
  have hw : 0 ≤ ∑ z, P.w z := Finset.sum_nonneg fun z _ => (hD.w_pos z).le
  have h4 : T * (rest / ((l : ℝ) - 1)) ≤ 2 * C1 * (P.f * (n + 1) * P.SE / l) := by
    have hi : 1 / ((l : ℝ) - 1) ≤ 2 / l := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have h1l : 0 ≤ 1 / ((l : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
    calc T * (rest / ((l : ℝ) - 1)) = T * rest * (1 / ((l : ℝ) - 1)) := by ring
      _ ≤ C1 * (P.f * P.k * P.SE) * (2 / l) :=
          mul_le_mul hD.rest_le hi h1l (by positivity)
      _ = _ := by rw [hkr]; ring
  have h8 := mul_le_mul_of_nonneg_left h1 hT.le
  rw [mul_add] at h8
  have hth := thl_nonneg P.k l
  unfold errB
  rw [hkr, ← hLdef, add_sub_cancel_right]
  have eA : L * P.m * (∑ z, P.w z) / l = L * (P.m * (∑ z, P.w z) / l) := by ring
  have eD : T * P.f * (n : ℝ) ^ 3 * L ^ 2 = L * (T * P.f * (n : ℝ) ^ 3 * L) := by ring
  rw [eA, eD]
  have pA : 0 ≤ P.m * (∑ z, P.w z) / l := by positivity
  have pB : 0 ≤ P.f * ((n : ℝ) + 1) * P.SE / l := by positivity
  have pC : 0 ≤ ((n : ℝ) + 1) * thl P.k l * ∑ z, P.w z := by positivity
  have pD : 0 ≤ T * P.f * (n : ℝ) ^ 3 * L := by positivity
  generalize P.m * (∑ z, P.w z) / l = A at *
  generalize P.f * ((n : ℝ) + 1) * P.SE / l = B at *
  generalize ((n : ℝ) + 1) * thl P.k l * ∑ z, P.w z = Cth at *
  generalize T * P.f * (n : ℝ) ^ 3 * L = D at *
  have qA : A ≤ L * A := le_mul_of_one_le_left pA hL
  have qD : D ≤ L * D := le_mul_of_one_le_left pD hL
  have r1 : 0 ≤ C1 * (L * A + Cth + L * D) := mul_nonneg hC1 (by linarith)
  nlinarith
end GlobalTheory.GoodDepth.ConjPkg
