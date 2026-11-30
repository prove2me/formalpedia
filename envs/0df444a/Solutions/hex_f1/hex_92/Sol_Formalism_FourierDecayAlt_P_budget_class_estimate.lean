-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.budget_class_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:49:54.117196+00:00
-- url     : https://prove2.me/submissions/400b76f0-86e3-49fc-9484-e0d362a4dcee

import Definitions.hex_a8.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutoffIteratedFDerivBounded
import Definitions.hex_5f.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BudgetClassEstimate
import Theorems.hex_d6.hex_7b.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_phi_bound
import Theorems.hex_79.hex_17.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_admissible_word_length_le
import Theorems.hex_07.hex_79.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_admissible_word_mem_lie
import Theorems.hex_26.hex_0c.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_ub_congr
import Theorems.hex_05.hex_d8.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_ubl_coefP
import Theorems.hex_f7.hex_04.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Dmin_cont
import Theorems.hex_df.hex_ad.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Dw_vanish
import Theorems.hex_cd.hex_30.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Gf_cont
import Theorems.hex_d5.hex_5f.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_InCC_opsum
import Theorems.hex_22.hex_04.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_apz
import Theorems.hex_14.hex_3b.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_ck
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_b4.hex_e9.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_right
import Theorems.hex_24.hex_d2.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Rw_vanish
import Theorems.hex_99.hex_51.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gN_ge_one
import Theorems.hex_11.hex_83.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gN_pos
import Theorems.hex_5f.hex_05.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_leib_bound
import Theorems.hex_26.hex_ce.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_sCkOn_mono
import Theorems.hex_d1.hex_38.Thm_Formalism_FourierDecayAlt_P_gram_function_last_minor
import Theorems.hex_b0.hex_7f.Thm_PI_UnitaryCorollaryDerivatives_CRH_Adm_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set
open scoped ComplexConjugate ContDiff Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH Formalism.FourierDecayAlt.P.AdmissibleLieWords
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : C6.BudgetClass := by
  intro k r Wp Wq _ _ _ _ _ D nf fib L o κ Θ ε de χ₀ A₀ F hε hde hχ hfib hΘ hF hsupp mm
  obtain ⟨_, ⟨δ₀, hδ₀, hχ0⟩, _⟩ := id hχ
  set Fc := C6.cutAll D χ₀ de L F with hFc
  set O : Set (Mat k r) := {g | Gf k r D.z D.z' g < ε} ∪
    ⋃ l ∈ L, {g | Complex.normSq (Dmin k r D.z D.z' g l) < δ₀ * de} with hOdef
  have hO : IsOpen O := (isOpen_lt (Gf_cont D.z D.z') continuous_const).union
    (isOpen_biUnion fun l _ => isOpen_lt (Complex.continuous_normSq.comp (Dmin_cont D.z D.z' l)) continuous_const)
  set S : Set (Mat k r) := {g | g ∈ GV k r ∧ ε ≤ Gf k r D.z D.z' g ∧
    ∀ l ∈ L, δ₀ * de ≤ Complex.normSq (Dmin k r D.z D.z' g l)} with hSdef
  have hSG : S ⊆ GV k r := fun g hg => hg.1
  have hnotO : ∀ g ∈ GV k r, g ∉ O → g ∈ S := by
    intro g hg hgO
    simp only [hOdef, mem_union, mem_setOf_eq, mem_iUnion, not_or, not_lt, not_exists] at hgO
    exact ⟨hg, hgO.1, fun l hl => hgO.2 l hl⟩
  have hdd : 0 < δ₀ * de := mul_pos hδ₀ hde
  have hcov : ∀ g ∈ GV k r, g ∈ O ∨ g ∈ C6.domL D L := by
    intro g hg
    by_cases hgO : g ∈ O
    · exact Or.inl hgO
    · right
      obtain ⟨_, h1, h2⟩ := hnotO g hg hgO
      refine ⟨hg, lt_of_lt_of_le hε h1, fun l hl h0 => ?_⟩
      have := h2 l hl
      rw [h0, map_zero] at this
      linarith
  have hFc0 : ∀ g ∈ GV k r, g ∈ O → Fc g = 0 := by
    intro g hg hgO
    simp only [hOdef, mem_union, mem_setOf_eq, mem_iUnion] at hgO
    rcases hgO with h | ⟨l, hl, h⟩
    · have : F g = 0 := by
        by_contra hne; exact absurd (hsupp g hg hne) (not_le.2 h)
      simp [hFc, C6.cutAll, this]
    · have : C6.chiAll D χ₀ de L g = 0 := by
        apply Finset.prod_eq_zero hl
        apply hχ0
        rw [div_lt_iff₀ hde]; linarith
      simp [hFc, C6.cutAll, this]
  set c₀ : ℝ := min (δ₀ * de) (min ε (ε ^ 2)) with hc₀
  have hc₀p : 0 < c₀ := lt_min hdd (lt_min hε (by positivity))
  have hSD : ∀ g ∈ S, ∀ l, (l ∈ L ∨ l = Fin.last (r + 1)) → c₀ ≤ Complex.normSq (Dmin k r D.z D.z' g l) := by
    intro g hg l hl
    rcases hl with hl | rfl
    · exact (min_le_left _ _).trans (hg.2.2 l hl)
    · have := Formalism.FourierDecayAlt.P.gram_function_last_minor k r D.z D.z' D.T_pos.le D.T'_pos.le g ε hg.2.1
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans this
  have hSGf : ∀ g ∈ S, c₀ ≤ Complex.normSq ((Gf k r D.z D.z' g : ℝ) : ℂ) := by
    intro g hg
    rw [Complex.normSq_ofReal]
    have h1 := hg.2.1
    have : ε ^ 2 ≤ Gf k r D.z D.z' g * Gf k r D.z D.z' g := by nlinarith
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans this
  have hS' : ∀ g ∈ S, g ∈ GV k r ∧ ε ≤ Gf k r D.z D.z' g := fun g hg => ⟨hg.1, hg.2.1⟩
  set V₀ : Set (Mat k r) := {g | 0 < Gf k r D.z D.z' g} ∩ ⋂ l ∈ L, {g | Dmin k r D.z D.z' g l ≠ 0} with hV₀
  have hV₀o : IsOpen V₀ := (isOpen_lt continuous_const (Gf_cont D.z D.z')).inter
    (isOpen_biInter_finset fun l _ => isOpen_ne_fun (Dmin_cont D.z D.z' l) continuous_const)
  have hSV : S ⊆ V₀ := by
    intro g hg
    refine ⟨lt_of_lt_of_le hε hg.2.1, mem_iInter₂.2 fun l hl => ?_⟩
    intro h0
    have := hg.2.2 l hl
    rw [show Dmin k r D.z D.z' g l = 0 from h0, map_zero] at this
    linarith
  show InCC _ mm (fun g => (Θ.map fun T => T.coef g (Rw T.word Fc g)).sum)
  apply InCC_opsum Θ (fun T g => T.coef g (Rw T.word Fc g))
  intro T hT
  obtain ⟨P, a, b, c, es, hP, hab, hlen, hlie, hco⟩ := hΘ.2.2 T hT
  obtain ⟨hΦck, CΦ, hCΦ0, hCΦ⟩ := phi_bound D hχ de L hF T.word T.word_lie mm
  have hcU := ubl_coefP D fib hfib L P a b c es hP hab hlie hε hS' hc₀p hSD hSGf mm
  obtain ⟨⟨Cc, hCc0, hUB⟩, -⟩ := hcU
  have hcT := ub_congr hV₀o hSV hSG (fun g hG hV => hco g ⟨hG, hV.1, fun l hl => mem_iInter₂.1 hV.2 l hl⟩) hUB
  have hPr : Pr O (C6.domL D L) mm T.coef (Rw T.word Fc) :=
    ⟨sCkOn_mono le_top (hΘ.1 T hT).1, hΦck, Rw_vanish hO T.word_lie hFc0⟩
  set fo := (es.map fun e => e.2.length).sum with hfo
  set γ := 3 * (r + 1) with hγ
  refine ⟨2 ^ mm * (Cc * CΦ), hPr.ck hO hcov, fun u v hu hv hl g hg => ?_⟩
  rw [dLR_eq]
  show gN g ^ _ * ‖Dw (wL u ++ wR v) (ap T.coef (Rw T.word Fc)) g‖ ≤ _
  have hW : admitted mm (wL u ++ wR v) := ⟨u, v, hu, hv, hl, rfl⟩
  have hlieW := admissible_word_mem_lie hW
  have hgp := gN_pos hg
  have hg1 := gN_ge_one hg
  by_cases hgO : g ∈ O
  · rw [Dw_vanish hO hlieW (hPr.mono zero_le).apz g hg hgO, norm_zero, mul_zero]
    positivity
  · have hgS := hnotO g hg hgO
    set W := wL u ++ wR v
    set e₀ : ℝ := (κ : ℝ) + (γ : ℝ) * ((o : ℝ) + mm) - A₀ with he₀
    set M := Cc * CΦ * gN g ^ e₀ with hM
    have hb := leib_bound hO hcov g hg M W T.coef (Rw T.word Fc) hlieW
      (hPr.mono (by exact_mod_cast admissible_word_length_le hW)) (by
        intro w₁ w₂ h₁ h₂ hl12
        have b1 := hcT w₁ (Adm_sub h₁ hW) g hgS
        have b2 := hCΦ w₂ (Adm_sub h₂ hW) g hg
        have hWl := admissible_word_length_le hW
        have hN : γ * fo + γ * w₁.length + (2 * r + 2) * (w₂.length + T.word.length) ≤ γ * (o + mm) := by
          have h1 : (2 * r + 2) * (w₂.length + T.word.length) ≤ γ * (w₂.length + T.word.length) :=
            Nat.mul_le_mul_right _ (by omega)
          have h2 : γ * fo + γ * w₁.length + γ * (w₂.length + T.word.length) ≤ γ * (o + mm) := by
            rw [← mul_add, ← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
          omega
        have hNr : ((γ * fo + γ * w₁.length + (2 * r + 2) * (w₂.length + T.word.length) : ℕ) : ℝ) ≤
            ((γ * (o + mm) : ℕ) : ℝ) := by exact_mod_cast hN
        have hex : ((κ + γ * fo + γ * w₁.length : ℕ) : ℝ) + (-A₀ + (((2 * r + 2) * (w₂.length +
            T.word.length) : ℕ) : ℝ)) ≤ e₀ := by
          rw [he₀]; push_cast at hNr ⊢; linarith
        calc ‖Dw w₁ T.coef g‖ * ‖Dw w₂ (Rw T.word Fc) g‖
            ≤ (Cc * gN g ^ (κ + γ * fo + γ * w₁.length)) *
              (CΦ * gN g ^ (-A₀ + (((2 * r + 2) * (w₂.length + T.word.length) : ℕ) : ℝ))) :=
              mul_le_mul b1 b2 (norm_nonneg _) (mul_nonneg hCc0 (by positivity))
          _ = Cc * CΦ * (gN g ^ (((κ + γ * fo + γ * w₁.length : ℕ) : ℝ)) *
              gN g ^ (-A₀ + (((2 * r + 2) * (w₂.length + T.word.length) : ℕ) : ℝ))) := by
              rw [Real.rpow_natCast]; ring
          _ = Cc * CΦ * gN g ^ (((κ + γ * fo + γ * w₁.length : ℕ) : ℝ) +
              (-A₀ + (((2 * r + 2) * (w₂.length + T.word.length) : ℕ) : ℝ))) := by
              rw [← Real.rpow_add hgp]
          _ ≤ M := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hg1 hex)
              (mul_nonneg hCc0 hCΦ0))
    have hA : gN g ^ (A₀ - κ - 3 * ((r : ℝ) + 1) * ((mm : ℝ) + o)) * gN g ^ e₀ = 1 := by
      rw [← Real.rpow_add hgp, he₀, hγ]
      have : A₀ - κ - 3 * ((r : ℝ) + 1) * ((mm : ℝ) + o) + ((κ : ℝ) + ((3 * (r + 1) : ℕ) : ℝ) * ((o : ℝ) + mm) - A₀)
          = 0 := by push_cast; ring
      rw [this, Real.rpow_zero]
    have h2 : (2 : ℝ) ^ W.length ≤ 2 ^ mm := pow_le_pow_right₀ (by norm_num) (admissible_word_length_le hW)
    calc gN g ^ (A₀ - κ - 3 * ((r : ℝ) + 1) * ((mm : ℝ) + o)) * ‖Dw W (ap T.coef (Rw T.word Fc)) g‖
        ≤ gN g ^ (A₀ - κ - 3 * ((r : ℝ) + 1) * ((mm : ℝ) + o)) * (2 ^ W.length * M) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 2 ^ W.length * (Cc * CΦ) * (gN g ^ (A₀ - κ - 3 * ((r : ℝ) + 1) * ((mm : ℝ) + o)) * gN g ^ e₀) := by
          rw [hM]; ring
      _ = 2 ^ W.length * (Cc * CΦ) := by rw [hA, mul_one]
      _ ≤ 2 ^ mm * (Cc * CΦ) := mul_le_mul_of_nonneg_right h2 (mul_nonneg hCc0 hCΦ0)
end Formalism.FourierDecayAlt.P
