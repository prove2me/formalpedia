-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_log_spread
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:40:29.0823+00:00
-- url     : https://prove2.me/submissions/ea065cb6-571e-45af-a496-b736f2f1b3a0

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_33.hex_37.Thm_Formalism_MainNotions_flipTwoThree_b_nums
import Theorems.hex_e0.hex_de.Thm_Formalism_MainNotions_flipTwoThree_b_lam_eq
import Theorems.hex_05.hex_63.Thm_Formalism_MainNotions_flipTwoThree_b_wJ_le
import Theorems.hex_65.hex_61.Thm_Formalism_MainNotions_flipTwoThree_b_spread_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {D : D7} {u : D.what₂.Word} {T g1 g2 : ℕ} {Cn x b L b' Sc eta : ℝ}
    (h : Nums D T g1 g2 Cn x b L b' Sc eta) (hw : Wts D u Cn x b b' Sc eta) (τ : D.what₂.Tau) :
    Real.log (((D.fm u).lam D.R.m τ).spread : ℝ) ≤ (Real.log (Cn + 4) + 1) * L := by
  obtain ⟨hL1, hCn, hb4, hbb, hN, hsm, hL, h8⟩ := b_nums h
  have hx : 2 ≤ x := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hv : 1 ≤ D.host.v := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have heta : 1 ≤ eta := h.2.2.2.2.2.2.2.1
  have hmt : (0 : ℝ) ≤ D.R.m * D.R.t := by positivity
  have hNp := D.R.N_pos D.R.m
  have hk : 0 < D.R.k := by have := D.R.m_add_three_le_k; omega
  have hm : 0 < D.R.m := by have := D.R.two_le_m; omega

  have e0 : ((((D.fm u).lam D.R.m τ).w ⟨0, hNp⟩ : ℤ) : ℝ) = (lamCol D u τ 0 : ℝ) := by
    have := b_lam_eq D u D.R.m le_rfl τ ⟨0, hNp⟩
    unfold lamLiftN at this
    rw [if_pos hk] at this
    exact_mod_cast congrArg (fun q : ℚ => (q : ℝ)) this

  have hlast : ¬ (D.R.N D.R.m - 1 < D.R.k) := by
    unfold Ranks.N
    have : 1 ≤ D.R.m * (D.R.t + 1) := Nat.mul_pos hm (Nat.succ_pos _)
    omega
  have e1 : ((((D.fm u).lam D.R.m τ).w ⟨D.R.N D.R.m - 1, by omega⟩ : ℤ) : ℝ) =
      -(wJ D u τ ((D.R.N D.R.m - 1 - D.R.k) / (D.R.t + 1)) : ℝ) := by
    have := b_lam_eq D u D.R.m le_rfl τ ⟨D.R.N D.R.m - 1, by omega⟩
    unfold lamLiftN at this
    rw [if_neg hlast] at this
    exact_mod_cast congrArg (fun q : ℚ => (q : ℝ)) this
  have hw2 := b_wJ_le h hw τ _ (D.R.blk_lt le_rfl ⟨D.R.N D.R.m - 1, by omega⟩ hlast)
  have hl0 : (lamCol D u τ 0 : ℝ) ≤ (Cn + 2) * (x * b) := by
    obtain ⟨-, h2, h3, -⟩ := hw τ
    have hxb : 0 ≤ x * b := by nlinarith
    by_cases ht : IsTop D τ
    · have := (h2 ht).2.1
      nlinarith
    · have h4 := (h3 ht 0 hk).2
      have h5 : Cn * Sc ≤ Cn * (x * b) := mul_le_mul_of_nonneg_left (by nlinarith) hCn
      nlinarith
  have hsp : (((D.fm u).lam D.R.m τ).spread : ℝ) ≤ (Cn + 4) * (x * b * D.host.v) := by
    unfold DomWeight.spread
    rw [dif_pos hNp]
    push_cast
    rw [e0, e1]
    have hxb : 2 * b ≤ x * b := by nlinarith
    have h9 : (Cn + 4) * (x * b) ≤ (Cn + 4) * (x * b * D.host.v) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      nlinarith
    nlinarith
  have hpos := b_spread_pos hNp ((D.fm u).lam D.R.m τ)
  calc Real.log (((D.fm u).lam D.R.m τ).spread : ℝ) ≤ Real.log ((Cn + 4) * (x * b * D.host.v)) :=
        Real.log_le_log (by linarith) hsp
    _ = Real.log (Cn + 4) + Real.log (x * b * D.host.v) := Real.log_mul (by linarith) (by linarith)
    _ ≤ Real.log (Cn + 4) * L + 1 * L := by
        have : 0 ≤ Real.log (Cn + 4) := Real.log_nonneg (by linarith)
        nlinarith
    _ = _ := by ring
end Formalism.MainNotions.flipTwoThree
