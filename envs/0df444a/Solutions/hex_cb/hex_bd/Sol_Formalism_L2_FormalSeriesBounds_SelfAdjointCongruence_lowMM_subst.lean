-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfAdjointCongruence.lowMM_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:22:28.680206+00:00
-- url     : https://prove2.me/submissions/24c3484c-6b00-4f82-8810-87f1dcb91172

import Definitions.hex_67.hex_c3.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingAt
import Definitions.hex_29.hex_74.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffLMulCvFrob
import Definitions.hex_c3.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffOneSubstCurve
import Theorems.hex_1c.hex_20.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointCongruence_LowMM_mul_int
import Theorems.hex_e5.hex_97.Thm_Formalism_L2_FormalSeriesBounds_GmExArith_mm_add
import Theorems.hex_27.hex_7f.Thm_Formalism_L2_FormalSeriesBounds_GmExArith_mm_zero
import Theorems.hex_70.hex_df.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_mul
import Theorems.hex_6f.hex_12.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_one
import Theorems.hex_f1.hex_09.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_pow
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_bc.hex_be.Thm_Formalism_L2_FormalSeriesBounds_mm_add
import Theorems.hex_54.hex_1a.Thm_Formalism_L2_FormalSeriesBounds_mm_zero
import Theorems.hex_80.hex_3f.Thm_P2M_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_mul_ge__92a579d41512
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.SelfAdjointCongruence
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence FirstVanishing
variable {C : Type} [Field C] [CharZero C] {V : VF C} {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.SelfAdjointCongruence
theorem _root_.solution {σ : Type} [Finite σ] {a : σ → PowerSeries C} (ha0 : ∀ s, MvPowerSeries.constantCoeff (a s) = 0)
    (haI : ∀ s, IntS V (a s)) (haL : ∀ s, LowMM V (a s)) {f : MvPowerSeries σ C} (hf : IntS V f)
    (hf0 : MvPowerSeries.constantCoeff f = 0) : LowMM V (MvPowerSeries.subst a f) := by
  intro n hn
  change V.MM (MvPowerSeries.coeff (Finsupp.single () n) (MvPowerSeries.subst a f))
  rw [MvPowerSeries.coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero ha0)]
  refine finsum_induction (fun x => V.MM x) mm_zero (fun x y hx hy => mm_add hx hy) fun e => ?_
  rw [smul_eq_mul]
  by_cases he : e = 0
  · subst he
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hf0, zero_mul]
    exact mm_zero
  · obtain ⟨s, hs⟩ := Finsupp.ne_iff.mp he
    have hs' : e s ≠ 0 := by simpa using hs
    have hmem : s ∈ e.support := Finsupp.mem_support_iff.2 hs'
    have hp : LowMM V (e.prod fun s m => a s ^ m) := by
      unfold Finsupp.prod
      rw [← Finset.mul_prod_erase _ _ hmem]
      obtain ⟨m, hm⟩ : ∃ m, e s = m + 1 := ⟨e s - 1, by omega⟩
      rw [hm]
      show LowMM V (a s ^ (m + 1) * ∏ x ∈ e.support.erase s, a x ^ e x)
      rw [pow_succ', mul_assoc]
      refine (haL s).mul_int (intS_mul (intS_pow (haI s) _) ?_)
      exact Finset.prod_induction _ (IntS V) (fun _ _ h1 h2 => intS_mul h1 h2) intS_one fun t _ => intS_pow (haI t) _
    exact mm_mul_ge' (hf e) (hp n hn)
end Formalism.L2.FormalSeriesBounds.SelfAdjointCongruence
