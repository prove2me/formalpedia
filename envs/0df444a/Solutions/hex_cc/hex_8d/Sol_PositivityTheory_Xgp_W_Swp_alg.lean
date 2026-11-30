-- Prove2me | solution 1 for PositivityTheory.Xgp.W.Swp.alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:48:17.179404+00:00
-- url     : https://prove2.me/submissions/22b7ce1d-f723-488b-a5ed-e8e056a4b728

import Mathlib
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin
import Definitions.hex_b9.hex_2f.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorColsBEqZero
import Theorems.hex_8d.hex_e6.Thm_PositivityTheory_Xgp_W_Swp_ca_mem
import Theorems.hex_16.hex_b6.Thm_PositivityTheory_Xgp_W_Swp_cb_notMem
import Theorems.hex_ea.hex_4f.Thm_PositivityTheory_Xgp_W_Swp_proper
import Theorems.hex_28.hex_95.Thm_PositivityTheory_Xgp_W_Swp_cols_b
import Theorems.hex_b0.hex_0b.Thm_PositivityTheory_Xgp_W_Swp_cols_prev
import Theorems.hex_b2.hex_3b.Thm_PositivityTheory_Xgp_W_Swp_cols_first
import Theorems.hex_0b.hex_8b.Thm_PositivityTheory_Xgp_W_Swp_prod_xi
import Theorems.hex_65.hex_09.Thm_P2M_PositivityTheory_Xgp_W_minor_empty__39033770aa2a
import Theorems.hex_1c.hex_f4.Thm_PositivityTheory_Xgp_W_cols_whole
import Theorems.hex_5c.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_detFac_ne_zero
import Theorems.hex_e4.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_mul_of_support
import Theorems.hex_e6.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_self_of_triangular
import Theorems.hex_86.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_support_omIdx
import Theorems.hex_b2.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_support_wIdx
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {N j : ℕ}
namespace PositivityTheory.Xgp.W
namespace Swp
theorem _root_.solution {a b ca cb : Fin N} (s : Swp N j a b ca cb) {E : Type} [Field E] {Ψ : Type} [DecidableEq Ψ] (τ : Ψ)
    (lam : Fin N → E) {T g bb H : Matrix (Fin N) (Fin N) E} (hT : IsBlockDiag j T) (hTd : T.det ≠ 0)
    (hH : IsBlockDiag j H) (hbb : IsBlockDiag j bb) (hbt : bb.BlockTriangular id) (hbd : ∀ c, bb c c ≠ 0)
    (e : T * H = g * bb) :
    (∏ i, facI N j a lam g i ^ xiCoef τ a (τ, i)) * bb cb cb =
      muI N j b H * bb ca ca * ∏ i, nI N j lam T bb i ^ xiCoef τ a (τ, i) := by
  have hj := s.hj
  have hb := s.hb
  have hab := s.hab
  have hbN := b.2
  have hD : detFac j a T ≠ 0 := CPts.detFac_ne_zero hj a hT hTd
  set D := detFac j a T with hDdef
  set P := ∏ c ∈ (stepCols N j a).erase ca, bb c c with hPdef
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ => hbd c
  have hPa : ∏ c ∈ stepCols N j a, bb c c = bb ca ca * P := (Finset.mul_prod_erase _ _ s.ca_mem).symm
  have hPb : ∏ c ∈ stepCols N j b, bb c c = bb cb cb * (bb ca ca * P) := by
    rw [s.cols_b, Finset.prod_insert s.cb_notMem, hPa]
  have hfa : facI N j a lam g a = 1 := if_pos s.proper
  have hna : nI N j lam T bb a = D * (bb ca ca * P) := by rw [nI, if_pos s.proper, hPa]
  have hDW : D = if j ≤ a then minorIJ T (wIdx N j) (wIdx N j) else 1 := by
    rw [hDdef, detFac, if_neg (show ¬ (a : ℕ) + 1 = N by omega), mul_one]
    exact if_congr (by omega) rfl rfl
  have h0 : (∏ i : Fin N, if (i : ℕ) + 1 = a then facI N j a lam g i else 1) * (D * P) =
      ∏ i : Fin N, if (i : ℕ) + 1 = a then nI N j lam T bb i else 1 := by
    by_cases ha : (a : ℕ) = 0
    · rw [Finset.prod_eq_one fun i _ => if_neg (by omega), Finset.prod_eq_one fun i _ => if_neg (by omega), hPdef,
        s.cols_first (Or.inl ha), Finset.prod_empty, hDW]
      split_ifs with h
      · rw [show wIdx N j = ∅ by
          ext c; have := c.2; simp only [wIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]; omega, minor_empty']
        simp
      · simp
    · let i₀ : Fin N := ⟨a - 1, by omega⟩
      have hi : (i₀ : ℕ) + 1 = a := by simp only [i₀]; omega
      have hs : ∀ f : Fin N → E, (∏ i : Fin N, if (i : ℕ) + 1 = a then f i else 1) = f i₀ := fun f => by
        rw [Finset.prod_eq_single i₀ (fun i _ h => if_neg fun e => h (Fin.ext (by omega))) (by simp), if_pos hi]
      rw [hs, hs, facI, nI]
      by_cases hp : IsProperStep N j i₀
      · have := hp.1
        rw [if_pos hp, if_pos hp, s.cols_prev hi hp, one_mul, hDW, detFac, if_neg (show ¬ (i₀ : ℕ) + 1 = N by omega),
          mul_one, hi]
      · have h1 : (i₀ : ℕ) + 1 = j := by by_contra h; exact hp ⟨h, by omega⟩
        rw [if_neg hp, if_neg hp, if_pos h1, if_neg (by omega), hPdef, s.cols_first (Or.inr (by omega)),
          Finset.prod_empty, hDW, detFac, if_neg (show ¬ (i₀ : ℕ) + 1 = N by omega), hi]
        ring
  have h1 : facI N j a lam g b * (D * (bb cb cb * (bb ca ca * P))) = muI N j b H * nI N j lam T bb b := by
    rw [facI, nI, muI, ← hPb]
    by_cases hp : IsProperStep N j b
    · have := hp.1
      rw [if_pos hp, if_pos hp, if_pos hp, hDW, detFac, if_neg hp.2, mul_one]
      congr 2
      exact if_congr (by omega) rfl rfl
    · rw [if_neg hp, if_neg hp, if_neg hp, ← minorIJ_self_of_triangular bb hbt, hDW, detFac]
      rcases cols_whole hj hp with ⟨h, hc⟩ | ⟨h, h', hc⟩
      · have e1 := congrArg (fun X => minorIJ X (wIdx N j) (wIdx N j)) e
        simp only [minorIJ_mul_of_support _ _ _ _ (support_wIdx hH),
          minorIJ_mul_of_support _ _ _ _ (support_wIdx hbb)] at e1
        have e2 : (if (b : ℕ) + 1 = N then minorIJ T (omIdx N j) (omIdx N j) else 1) = 1 := by
          split_ifs with h'
          · rw [show omIdx N j = ∅ by
              ext c; simp only [omIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false]; omega, minor_empty']
          · rfl
        rw [hc, e2, if_pos h, if_pos (by omega), if_neg (by omega), if_pos (by omega)]
        linear_combination (-lam b) * e1
      · have e1 := congrArg (fun X => minorIJ X (omIdx N j) (omIdx N j)) e
        simp only [minorIJ_mul_of_support _ _ _ _ (support_omIdx hH),
          minorIJ_mul_of_support _ _ _ _ (support_omIdx hbb)] at e1
        rw [hc, if_neg h, if_pos (by omega), if_pos (by omega), if_pos h']
        linear_combination (-lam b * minorIJ T (wIdx N j) (wIdx N j)) * e1
  rw [s.prod_xi, s.prod_xi, hfa, hna, ← h0]
  have h2 := hbd ca
  have h3 := hbd cb
  have h4 : facI N j a lam g b = muI N j b H * nI N j lam T bb b / (D * (bb cb cb * (bb ca ca * P))) :=
    eq_div_of_mul_eq (by positivity) h1
  rw [h4]
  field_simp
end Swp
end PositivityTheory.Xgp.W
