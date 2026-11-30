-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.rank_maximal_of_nondegenerate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:39:23.386274+00:00
-- url     : https://prove2.me/submissions/505977e8-b378-48e8-bead-dfb6ec62f3e0

import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_15.hex_95.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartFB
import Definitions.hex_6b.hex_1c.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalOfNondegenerate
import Theorems.hex_ac.hex_c0.Thm_Formalism_L2_FormalSeriesBounds_RawChart_mem_tySet_iff
import Theorems.hex_54.hex_1a.Thm_Formalism_L2_FormalSeriesBounds_mm_zero
import Theorems.hex_a6.hex_b0.Thm_Formalism_L2_FormalSeriesBounds_mm_mul_ge
import Theorems.hex_e1.hex_9b.Thm_Formalism_L2_FormalSeriesBounds_mm_sum
import Theorems.hex_08.hex_9c.Thm_Formalism_L2_FormalSeriesBounds_hom_of_good
import Theorems.hex_89.hex_ef.Thm_Formalism_L2_FormalSeriesBounds_coeff1_of_good
import Theorems.hex_e1.hex_f4.Thm_Formalism_L2_FormalSeriesBounds_Cart_Good_wd
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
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
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (h1 : RankMaximalInitialCoefficient) : RankMaximalOfNondegenerate := by
  intro C _ _ V O _ _ dd Y d _ I _ p hN hrk Hc hAlt g a hbig w x hG hc0 c
  by_contra hwc
  obtain ⟨γ, lam, hW⟩ := ((Y.raw p).mem_tySet_iff V g x).1 hG.1.1
  obtain ⟨b, hb, hbc⟩ := h1 C V O dd Y d I p hrk Hc hAlt g a hbig w x hG hc0 γ lam hW
  refine hN γ hW.1 ?_ ?_ ⟨b, hb, hbc⟩
  · by_contra hall
    push Not at hall
    apply hwc
    obtain ⟨wd, hwd, hsat⟩ := p.u_sat g
    have hU : ∀ i, V.MM (∑ c', (Y.raw p).u g c' i * w c') := fun i => by
      rw [← coeff1_of_good Y p hG.1.2.1 hG.2 hW.1 hW.2.2.1 i]
      exact hall i
    have e : w c = ∑ i, (∑ c', (Y.raw p).u g c' i * w c') * wd i c := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      have : ∀ c', ∑ i, (Y.raw p).u g c' i * w c' * wd i c = w c' * (if c' = c then 1 else 0) := by
        intro c'
        rw [← hsat c' c, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        show p.u g c' i * w c' * wd i c = w c' * (p.u g c' i * wd i c)
        ring
      simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [e]
    exact mm_sum _ _ fun i _ => mm_mul_ge (hU i) (hwd i c)
  · intro i μ hμ0 hμ1
    rw [hom_of_good Y p hG.1.2.1 hG.2 hW.1 hW.2.2.1 i μ hμ0 hμ1]
    exact mm_zero
end Formalism.L2.FormalSeriesBounds
