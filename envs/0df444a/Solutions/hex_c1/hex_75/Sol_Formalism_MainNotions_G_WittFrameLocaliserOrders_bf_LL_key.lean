-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_LL_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:12:05.876922+00:00
-- url     : https://prove2.me/submissions/e59764d8-d29e-48cd-a755-e84fbf1d9cf6

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_cb.hex_33.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_tp_spec
import Theorems.hex_8a.hex_6c.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_cu
import Theorems.hex_55.hex_f1.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_class
import Theorems.hex_21.hex_5b.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_card_image
import Theorems.hex_0f.hex_d0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_u_le
import Theorems.hex_2d.hex_3a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_LL_mem
import Theorems.hex_c6.hex_c5.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_LL_first
import Theorems.hex_8a.hex_c3.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_LL_last

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {n' : ℕ} [NeZero n'] (TT : Finset (Fin n')) (r u : ℕ)
variable {TT r u} {J : ℕ} {B : ℤ → ℤ} (hr : 2 ≤ r) (hu : 1 ≤ u) (hMT : ∀ j, bf_MT TT r u (B j))
  (hstep : ∀ j, B j + ((6 * r + 1 : ℕ) : ℤ) * u ≤ B (j + 1))
include hr hu hMT hstep
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (j x : ℤ) (hx : x ∈ (bf_F TT r u J B).LLset j)
    (hc : (((bf_F TT r u J B).LLset j).filter (· ≤ x)).card ≤ r ∨
      ((bf_F TT r u J B).LLset j).card < (((bf_F TT r u J B).LLset j).filter (· ≤ x)).card + r) :
    ∃ (b : ℤ) (c : ℕ), bf_MT TT r u b ∧ Even c ∧ 1 ≤ c ∧ c ≤ 6 * r + 1 ∧ x = bf_tp TT u b c := by
  have hx' := (bf_LL_mem hr j x).1 hx
  have hs := hstep (j - 1)
  rw [sub_add_cancel] at hs
  rcases hc with hc | hc
  · have hlt : x < B (j - 1) + ((6 * r + 1 : ℕ) : ℤ) * u := by
      by_contra hcon
      have hcon' := not_lt.1 hcon
      have hS1 := bf_card_image TT r u (hMT (j - 1)) (4 * r + 2) r ⟨2 * r + 1, by ring⟩ (by omega)
        (fun k hk => by omega)
      have hlt1 : ∀ y ∈ (range r).image (fun k => bf_tp TT u (B (j - 1)) (4 * r + 2 + 2 * k)), y < x := by
        intro y hy
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
        have hk' := mem_range.1 hk
        have A := bf_tp_spec TT r u (hMT (j - 1)) (c := 4 * r + 2 + 2 * k) (by omega) (by omega)
          ⟨2 * r + 1 + k, by ring⟩
        have h1 := bf_cu (show 4 * r + 2 + 2 * k ≤ 6 * r + 1 by omega) u
        linarith [A.1.2.1]
      have hsub : insert x ((range r).image (fun k => bf_tp TT u (B (j - 1)) (4 * r + 2 + 2 * k))) ⊆
          ((bf_F TT r u J B).LLset j).filter (· ≤ x) := by
        intro y hy
        rcases mem_insert.1 hy with h | h
        · rw [h]; exact mem_filter.2 ⟨hx, le_rfl⟩
        · have hl := hlt1 y h
          obtain ⟨k, hk, rfl⟩ := mem_image.1 h
          exact mem_filter.2 ⟨bf_LL_first hr hMT hstep j (mem_range.1 hk), le_of_lt hl⟩
      have hnot : x ∉ (range r).image (fun k => bf_tp TT u (B (j - 1)) (4 * r + 2 + 2 * k)) :=
        fun h => lt_irrefl _ (hlt1 x h)
      have := card_le_card hsub
      rw [card_insert_of_notMem hnot, hS1] at this
      omega
    have A := bf_tp_spec TT r u (hMT (j - 1)) (c := 4 * r) (by omega) (by omega) ⟨2 * r, by ring⟩
    have h2 := bf_u_le (show 1 ≤ 4 * r by omega) u
    obtain ⟨c, h1, h2, h3, h4⟩ := bf_class TT r u (hMT (j - 1)) hu hx'.2 (by linarith [A.1.1, hx'.1.1]) hlt
    exact ⟨B (j - 1), c, hMT _, h1, h2, h3, h4⟩
  · have hge : B j ≤ x := by
      by_contra hcon
      have hcon' := not_le.1 hcon
      have hS2 := bf_card_image TT r u (hMT j) 2 r ⟨1, by ring⟩ (by omega) (fun k hk => by omega)
      have hgt : ∀ y ∈ (range r).image (fun k => bf_tp TT u (B j) (2 + 2 * k)), x < y := by
        intro y hy
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
        have hk' := mem_range.1 hk
        have A := bf_tp_spec TT r u (hMT j) (c := 2 + 2 * k) (by omega) (by omega) ⟨1 + k, by ring⟩
        have h1 := bf_u_le (show 1 ≤ 2 + 2 * k by omega) u
        linarith [A.1.1]
      have hsub : (range r).image (fun k => bf_tp TT u (B j) (2 + 2 * k)) ∪
          ((bf_F TT r u J B).LLset j).filter (· ≤ x) ⊆ (bf_F TT r u J B).LLset j := by
        intro y hy
        rcases mem_union.1 hy with h | h
        · obtain ⟨k, hk, rfl⟩ := mem_image.1 h
          exact bf_LL_last hr hMT hstep j (mem_range.1 hk)
        · exact (mem_filter.1 h).1
      have hdis : Disjoint ((range r).image (fun k => bf_tp TT u (B j) (2 + 2 * k)))
          (((bf_F TT r u J B).LLset j).filter (· ≤ x)) := by
        rw [disjoint_left]
        intro y hy hy2
        have := hgt y hy
        have := (mem_filter.1 hy2).2
        omega
      have := card_le_card hsub
      rw [card_union_of_disjoint hdis, hS2] at this
      omega
    have Bq := bf_tp_spec TT r u (hMT j) (c := 2 * r + 2) (by omega) (by omega) ⟨r + 1, by ring⟩
    have h1 := bf_cu (show 2 * r + 2 ≤ 6 * r + 1 by omega) u
    obtain ⟨c, h1, h2, h3, h4⟩ := bf_class TT r u (hMT j) hu hx'.2 hge (by linarith [Bq.1.2.1, hx'.1.2])
    exact ⟨B j, c, hMT _, h1, h2, h3, h4⟩
end Formalism.MainNotions.G.WittFrameLocaliserOrders
