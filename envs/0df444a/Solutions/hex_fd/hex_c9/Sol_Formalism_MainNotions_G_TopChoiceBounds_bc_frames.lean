-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bc_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:21:31.088201+00:00
-- url     : https://prove2.me/submissions/b37ab455-cffd-4491-abd2-8550ac69e7df

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Theorems.hex_1f.hex_fe.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_F_fr
import Theorems.hex_c6.hex_c5.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_LL_first
import Theorems.hex_c1.hex_75.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_LL_key
import Theorems.hex_21.hex_5b.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_card_image
import Theorems.hex_ee.hex_9f.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_cell
import Theorems.hex_55.hex_f1.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_class
import Theorems.hex_8a.hex_6c.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_cu
import Theorems.hex_48.hex_c4.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_gapGt
import Theorems.hex_56.hex_63.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_tp_lt
import Theorems.hex_e1.hex_48.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_tp_shift
import Theorems.hex_cb.hex_33.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_tp_spec
import Theorems.hex_0f.hex_d0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_u_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions.CornerGLContinuity
open Finset Classical Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' : ℕ} [NeZero n']
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (TT : Finset (Fin n')) (r u L₂ Gp M J : ℕ) (B : ℤ → ℤ) (sidx : ℤ → ℕ) (hr : 2 ≤ r) (hu : 1 ≤ u)
    (hL : L₂ < u) (hG : (M + 3) * ((6 * r + 1) * u) ≤ Gp) (hS : bf_Seq TT r u M J B sidx) :
    ∃ F : Frames n' r, F.TT = TT ∧
      1 ≤ F.J ∧
      (∀ j : ℤ, ∀ i, F.fr (j + F.J) i = F.fr j i + n') ∧
      (∀ j : ℤ, ∀ i, i + 1 < r → F.fr j i < F.fr j (i + 1)) ∧
      (∀ j : ℤ, F.fr j (r - 1) < F.fr (j + 1) 0) ∧
      (∀ j : ℤ, ∀ i, i < r → posOf n' (F.fr j i) ∈ F.TT ∧ Even (F.fr j i)) ∧
      (∀ j : ℤ, ∀ i, ∀ x : ℤ, i + 1 < r → F.fr j i < x → x < F.fr j (i + 1) → posOf n' x ∉ F.TT) ∧
      (∀ j : ℤ, r ≤ (F.LLset j).card ∧
        ∀ x ∈ F.LLset j, (((F.LLset j).filter (· ≤ x)).card ≤ r ∨
          (F.LLset j).card < ((F.LLset j).filter (· ≤ x)).card + r) → Even x) ∧
      (∀ j : ℤ, ∃ s < n' / ((6 * r + 1) * u), Formalism.G0.Marked (TT.map Fin.valEmbedding) r u s ∧
        ∀ i < r, (F.fr j i % (n' : ℤ)).toNat ∈ Formalism.G0.cell r u s (2 * r + 2 + 2 * i)) ∧
      (∀ s < n' / ((6 * r + 1) * u), Formalism.G0.Marked (TT.map Fin.valEmbedding) r u s →
        ∃ j : ℤ, (F.fr j 0 % (n' : ℤ)).toNat ∈ Formalism.G0.cell r u s (2 * r + 2)) ∧
      (∀ j : ℤ, F.fr j (r - 1) - F.fr (j - 1) 0 < Gp) ∧
      (∀ j : ℤ, ∀ x ∈ F.LLset j, (((F.LLset j).filter (· ≤ x)).card ≤ r ∨
          (F.LLset j).card < ((F.LLset j).filter (· ≤ x)).card + r) → F.GapGt L₂ j x) ∧
      (∀ j : ℤ, F.GapGt L₂ j (F.fr j 0)) := by
  obtain ⟨hJ, hper, hMT, hstep, hbd, hidx, hall⟩ := hS
  have hev : ∀ i, Even (2 * r + 2 + 2 * i) := fun i => ⟨r + 1 + i, by ring⟩
  refine ⟨bf_F TT r u J B, rfl, hJ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j i
    by_cases hi : i < r
    · show (bf_F TT r u J B).fr (j + (J : ℤ)) i = _
      rw [bf_F_fr TT r u J B _ hi, bf_F_fr TT r u J B _ hi, hper]
      exact bf_tp_shift TT r u (hMT j) (by rw [← hper]; exact hMT _) (by omega) (by omega) (hev i)
    · show (if i < r then _ else B (j + (J : ℤ))) = (if i < r then _ else B j) + (n' : ℤ)
      rw [if_neg hi, if_neg hi]
      exact hper j
  · intro j i hi
    rw [bf_F_fr TT r u J B _ (show i < r by omega), bf_F_fr TT r u J B _ hi]
    exact bf_tp_lt TT r u (hMT j) (by omega) (by omega) (hev i) (hev (i + 1)) (by omega)
  · intro j
    rw [bf_F_fr TT r u J B _ (show r - 1 < r by omega), bf_F_fr TT r u J B _ (show 0 < r by omega)]
    have A := bf_tp_spec TT r u (hMT j) (c := 2 * r + 2 + 2 * (r - 1)) (by omega) (by omega) (hev _)
    have Bq := bf_tp_spec TT r u (hMT (j + 1)) (c := 2 * r + 2 + 2 * 0) (by omega) (by omega) (hev _)
    have h1 := bf_cu (show 2 * r + 2 + 2 * (r - 1) ≤ 6 * r + 1 by omega) u
    have h2 := bf_u_le (show 1 ≤ 2 * r + 2 + 2 * 0 by omega) u
    linarith [A.1.2.1, Bq.1.1, hstep j]
  · intro j i hi
    rw [bf_F_fr TT r u J B _ hi]
    have A := bf_tp_spec TT r u (hMT j) (c := 2 * r + 2 + 2 * i) (by omega) (by omega) (hev _)
    exact ⟨A.1.2.2.1, A.1.2.2.2⟩
  · intro j i x hi h1 h2 hx
    rw [bf_F_fr TT r u J B _ (show i < r by omega)] at h1
    rw [bf_F_fr TT r u J B _ hi] at h2
    have A := bf_tp_spec TT r u (hMT j) (c := 2 * r + 2 + 2 * i) (by omega) (by omega) (hev _)
    have A2 := bf_tp_spec TT r u (hMT j) (c := 2 * r + 2 + 2 * (i + 1)) (by omega) (by omega) (hev _)
    have g1 := bf_u_le (show 1 ≤ 2 * r + 2 + 2 * i by omega) u
    have g2 := bf_cu (show 2 * r + 2 + 2 * (i + 1) ≤ 6 * r + 1 by omega) u
    obtain ⟨c, hce, hc1, hc2, hxc⟩ := bf_class TT r u (hMT j) hu hx (by linarith [A.1.1]) (by linarith [A2.1.2.1])
    obtain ⟨m, hm⟩ := hce
    rcases Nat.lt_trichotomy c (2 * r + 2 + 2 * i) with h | h | h
    · have := bf_tp_lt TT r u (hMT j) hc1 (by omega) ⟨m, hm⟩ (hev i) h
      omega
    · rw [h] at hxc; omega
    · rcases Nat.lt_trichotomy c (2 * r + 2 + 2 * (i + 1)) with h' | h' | h'
      · omega
      · rw [h'] at hxc; omega
      · have := bf_tp_lt TT r u (hMT j) (by omega) hc2 (hev (i + 1)) ⟨m, hm⟩ h'
        omega
  · intro j
    refine ⟨?_, ?_⟩
    · have hS1 := bf_card_image TT r u (hMT (j - 1)) (4 * r + 2) r ⟨2 * r + 1, by ring⟩ (by omega)
        (fun k hk => by omega)
      refine le_trans (le_of_eq hS1.symm) (card_le_card fun y hy => ?_)
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
      exact bf_LL_first hr hMT hstep j (mem_range.1 hk)
    · intro x hx hc
      obtain ⟨b, c, hb, he, h1, h2, rfl⟩ := bf_LL_key hr hu hMT hstep j x hx hc
      exact (bf_tp_spec TT r u hb h1 h2 he).1.2.2.2
  · intro j
    obtain ⟨h1, h2, q, hq⟩ := hidx j
    refine ⟨sidx j, h1, h2, fun i hi => ?_⟩
    rw [bf_F_fr TT r u J B _ hi]
    exact bf_cell (hMT j) (sidx j) q hq h1 (by omega) (by omega) (hev i)
  · intro s hs hM
    obtain ⟨j, rfl⟩ := hall s hs hM
    obtain ⟨h1, h2, q, hq⟩ := hidx j
    refine ⟨j, ?_⟩
    rw [bf_F_fr TT r u J B _ (show 0 < r by omega)]
    exact bf_cell (hMT j) (sidx j) q hq h1 (by omega) (by omega) (hev 0)
  · intro j
    rw [bf_F_fr TT r u J B _ (show r - 1 < r by omega), bf_F_fr TT r u J B _ (show 0 < r by omega)]
    have A := bf_tp_spec TT r u (hMT j) (c := 2 * r + 2 + 2 * (r - 1)) (by omega) (by omega) (hev _)
    have Bq := bf_tp_spec TT r u (hMT (j - 1)) (c := 2 * r + 2 + 2 * 0) (by omega) (by omega) (hev _)
    have h1 := bf_cu (show 2 * r + 2 + 2 * (r - 1) ≤ 6 * r + 1 by omega) u
    have h2 := bf_u_le (show 1 ≤ 2 * r + 2 + 2 * 0 by omega) u
    have h3 := hbd (j - 1)
    rw [sub_add_cancel] at h3
    have h4 : ((M + 3 : ℕ) : ℤ) * (((6 * r + 1 : ℕ) : ℤ) * u) ≤ Gp := by exact_mod_cast hG
    have h5 : ((M + 3 : ℕ) : ℤ) * (((6 * r + 1 : ℕ) : ℤ) * u) =
        ((M + 2 : ℕ) : ℤ) * (((6 * r + 1 : ℕ) : ℤ) * u) + ((6 * r + 1 : ℕ) : ℤ) * u := by push_cast; ring
    linarith [A.1.2.1, Bq.1.1]
  · intro j x hx hc
    obtain ⟨b, c, hb, he, h1, h2, rfl⟩ := bf_LL_key hr hu hMT hstep j x hx hc
    exact bf_gapGt hL j hb h1 h2 he
  · intro j
    rw [bf_F_fr TT r u J B _ (show 0 < r by omega)]
    exact bf_gapGt hL j (hMT j) (by omega) (by omega) (hev 0)
end Formalism.MainNotions.G.TopChoiceBounds
