-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.HookProductWeightBounds.FInert_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:51:03.549133+00:00
-- url     : https://prove2.me/submissions/7593c2a6-db85-4896-8afd-a51e73539fb7

import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_43.hex_3d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_CardLiftsEq
import Definitions.hex_38.hex_bf.Def_Formalism_SharpRestriction_Divisibility_HookProducts_LwPNonneg
import Theorems.hex_ae.hex_09.Thm_Formalism_HC_Frame_card_A
import Theorems.hex_33.hex_dc.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_card_Tau
import Theorems.hex_4c.hex_a8.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_f_eq
import Theorems.hex_8f.hex_0f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_szPol
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a6.hex_94.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_sz_lpF_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.HookProductWeightBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.DIV.Proofs.HHParts
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.DIV.HookProducts.HookProductWeightBounds
theorem _root_.solution (j : ℕ) (W : ℝ) (hW0 : 0 ≤ W) (hW : ∀ τ, 0 ≤ wj D j τ ∧ wj D j τ ≤ W) (hk : 1 ≤ (D.R.k : ℝ))
    (hf : (D.R.f : ℝ) ≤ Formalism.MainNotions.DIV.Proofs.szPol L) (p : ℕ) (hp : p.Prime) :
    FInert D j p ≤ 4 * Formalism.MainNotions.DIV.Proofs.szPol L * ((D.R.k : ℝ) - 1) * W / p := by
  classical
  set Pz := Formalism.MainNotions.DIV.Proofs.szPol L with hPz
  have hP1 : 1 ≤ Pz := one_le_szPol L
  have hk0 : 0 ≤ (D.R.k : ℝ) - 1 := by linarith
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hq : (p : ℝ) ≤ (p : ℝ) ^ 2 - 1 := by nlinarith
  have hq0 : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by linarith
  have hA : 0 ≤ ((D.R.k : ℝ) - 1) * W := mul_nonneg hk0 hW0
  unfold FInert
  split_ifs with hc
  · have hterm : ∀ τ : D.what₂.Tau, ((D.R.k : ℝ) - 1) * wj D j τ / ((p : ℝ) ^ 2 - 1) ≤ ((D.R.k : ℝ) - 1) * W / p := by
      intro τ
      rw [div_le_div_iff₀ hq0 hp0]
      have h1 : ((D.R.k : ℝ) - 1) * wj D j τ ≤ ((D.R.k : ℝ) - 1) * W := mul_le_mul_of_nonneg_left (hW τ).2 hk0
      have h2 : 0 ≤ ((D.R.k : ℝ) - 1) * wj D j τ := mul_nonneg hk0 (hW τ).1
      nlinarith
    refine le_trans (Finset.sum_le_sum fun τ _ => hterm τ) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc1 : ((Finset.univ : Finset D.what₂.Tau).card : ℝ) ≤ Pz := card_Tau (L := L)
    have hB : 0 ≤ ((D.R.k : ℝ) - 1) * W / p := div_nonneg hA hp0.le
    have e : 4 * Pz * ((D.R.k : ℝ) - 1) * W / p = 4 * Pz * (((D.R.k : ℝ) - 1) * W / p) := by ring
    rw [e]
    nlinarith
  · have hn0 : (0 : ℝ) < nP D p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hg : (p : ℝ) / ((p : ℝ) ^ 2 - 1) ≤ 2 / p := by
      rw [div_le_div_iff₀ hq0 hp0]
      nlinarith
    have hg0 : 0 ≤ (p : ℝ) / ((p : ℝ) ^ 2 - 1) := div_nonneg hp0.le hq0.le
    have horb : ∀ z : Bool × HH D, FOrb D j p z ≤ 2 / p * ((nP D p : ℝ) * (((D.R.k : ℝ) - 1) * W)) := by
      intro z
      unfold FOrb
      refine le_trans (Formalism.MainNotions.WeilJacquetShalikaLaw.Proof.sz_lpF_le _ _ _) ?_
      have hs : ∑ s : ZMod (nP D p), ((D.R.k : ℝ) - 1) * wPl D j (posPl D p z s.val) ≤
          (nP D p : ℝ) * (((D.R.k : ℝ) - 1) * W) := by
        refine le_trans (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hW _).2 hk0) ?_
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hs0 : 0 ≤ (nP D p : ℝ) * (((D.R.k : ℝ) - 1) * W) := mul_nonneg hn0.le hA
      calc (p : ℝ) / ((p : ℝ) ^ 2 - 1) * ∑ s : ZMod (nP D p), ((D.R.k : ℝ) - 1) * wPl D j (posPl D p z s.val)
          ≤ (p : ℝ) / ((p : ℝ) ^ 2 - 1) * ((nP D p : ℝ) * (((D.R.k : ℝ) - 1) * W)) :=
            mul_le_mul_of_nonneg_left hs hg0
        _ ≤ 2 / p * ((nP D p : ℝ) * (((D.R.k : ℝ) - 1) * W)) := mul_le_mul_of_nonneg_right hg hs0
    have hsum : ∑ z : Bool × HH D, FOrb D j p z ≤
        (Fintype.card (Bool × HH D) : ℝ) * (2 / p * ((nP D p : ℝ) * (((D.R.k : ℝ) - 1) * W))) := by
      refine le_trans (Finset.sum_le_sum fun z _ => horb z) ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Bool × HH D) : ℝ) ≤ Pz := by
      rw [Fintype.card_prod, Fintype.card_bool, Formalism.HC.Frame.card_A]
      have hfe : (D.R.f : ℝ) = 2 * D.R.n := Formalism.MainNotions.DIV.Proofs.HHParts.f_eq
      have hn : (D.R.n : ℝ) = (D.R.ord : ℝ) := rfl
      push_cast
      rw [← hn]
      linarith
    rw [div_le_iff₀ hn0]
    have hB : 0 ≤ 2 / p * ((nP D p : ℝ) * (((D.R.k : ℝ) - 1) * W)) :=
      mul_nonneg (div_nonneg zero_le_two hp0.le) (mul_nonneg hn0.le hA)
    have h1 : (Fintype.card (Bool × HH D) : ℝ) * (2 / p * ((nP D p : ℝ) * (((D.R.k : ℝ) - 1) * W))) ≤
        Pz * (2 / p * ((nP D p : ℝ) * (((D.R.k : ℝ) - 1) * W))) := mul_le_mul_of_nonneg_right hcard hB
    have e : 4 * Pz * ((D.R.k : ℝ) - 1) * W / p * (nP D p : ℝ) =
        2 * (Pz * (2 / p * ((nP D p : ℝ) * (((D.R.k : ℝ) - 1) * W)))) := by
      field_simp
      ring
    rw [e]
    have hPB : 0 ≤ Pz * (2 / p * ((nP D p : ℝ) * (((D.R.k : ℝ) - 1) * W))) := mul_nonneg (by linarith) hB
    linarith
end Formalism.MainNotions.DIV.HookProducts.HookProductWeightBounds
