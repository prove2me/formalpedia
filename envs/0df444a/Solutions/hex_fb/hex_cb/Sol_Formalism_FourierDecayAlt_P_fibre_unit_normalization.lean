-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.fibre_unit_normalization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:13:54.164049+00:00
-- url     : https://prove2.me/submissions/01d8d705-0e64-4c93-8b4b-aeeec1fc5faa

import Definitions.hex_89.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SplLen
import Definitions.hex_6b.hex_67.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_PolynomialBound
import Definitions.hex_79.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleOfUnitWords
import Theorems.hex_74.hex_50.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_sc_one
import Theorems.hex_86.hex_cc.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_Phh_cd
import Theorems.hex_0e.hex_fb.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_Phh_bound
import Theorems.hex_09.hex_47.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_sqrt_div_eq
import Theorems.hex_07.hex_e2.Thm_Formalism_FourierDecayAlt_P_admissible_of_unit_words
import Theorems.hex_5c.hex_64.Thm_Formalism_FourierDecayAlt_P_poly_adm
import Theorems.hex_bb.hex_15.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_dw_clm
import Theorems.hex_30.hex_13.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_fdb
import Theorems.hex_5a.hex_1a.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_spl_len
import Theorems.hex_e6.hex_54.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Dw_congr_loc
import Theorems.hex_c6.hex_94.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Dw_smul
import Theorems.hex_99.hex_51.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gN_ge_one
import Theorems.hex_11.hex_83.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gN_pos
import Theorems.hex_84.hex_72.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_len_LR
import Theorems.hex_fa.hex_f5.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_lie_LR
import Theorems.hex_1b.hex_a8.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_unit_lie
import Theorems.hex_b0.hex_7f.Thm_PI_UnitaryCorollaryDerivatives_CRH_Adm_sub
import Theorems.hex_14.hex_8c.Thm_PI_UnitaryCorollaryDerivatives_CRH_leibB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH Formalism.FourierDecayAlt.P.AdmissibleLieWords
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : C6.FibUnit := by
  intro k r m om Gp T hom hGp hT _ ε hε i
  set ψ : Mat k r → ℂ := fun g => ((Gp g : ℝ) : ℂ) with hψdef
  obtain ⟨hψc, CG, hCG0, hCG⟩ := poly_adm (n := i) hGp
  have hGpc : Continuous Gp := by
    have : Gp = fun g => (ψ g).re := by funext g; simp [hψdef]
    rw [this]; exact Complex.continuous_re.comp hψc.continuous

  obtain ⟨C₁, hC₁0, hC₁⟩ := fdb ψ hψc {g | g ∈ GV k r ∧ ε ≤ Gp g} {z : ℂ | ε ≤ z.re}
    (fun g hg => by simpa [hψdef] using hg.2) gN (fun g hg => gN_ge_one hg.1) (2 * r + 2) 0 CG i
    (by
      intro w hw hne g hg
      have h1 := hCG w hw g hg.1
      have hl : 1 ≤ w.length := List.length_pos_iff.mpr hne
      refine h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (gN_ge_one hg.1) ?_) hCG0)
      nlinarith)
    i ℂ (Phh ε) (Phh_cd hε) (Phh_bound hε)

  have hoa : ∀ a, ContDiff ℝ ∞ (fun g => om g a) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ w, admitted i w → ∀ g ∈ GV k r,
      ‖Dw w (fun g => om g a) g‖ ≤ C * gN g ^ (r + 1) := fun a => poly_adm (hom a)
  choose hoc Co hCo0 hCo using hoa
  set C₂ : ℝ := ∑ a, Co a with hC₂
  have hC₂0 : 0 ≤ C₂ := Finset.sum_nonneg fun a _ => hCo0 a
  have hCoa : ∀ a, Co a ≤ C₂ := fun a => Finset.single_le_sum (fun b _ => hCo0 b) (Finset.mem_univ a)
  refine ⟨Real.sqrt T * (2 ^ i * (C₁ * C₂)), fun u v huv g hg hεg => ?_⟩
  set w := wL u ++ wR v with hw
  have hwA : admitted i w := admissible_of_unit_words huv
  have hwl : w.length = i := by rw [hw, len_LR]; exact huv.2.2
  have hlie : ∀ x ∈ w, inLie k r x.2 := lie_LR (unit_lie huv.1) (unit_lie huv.2.1)

  set Ut : Mat k r → (Fin m → ℂ) := fun g a => (Real.sqrt T : ℂ) * (Phh ε (ψ g) * om g a) with hUt
  have hUtc : ContDiff ℝ ∞ Ut :=
    contDiff_pi.2 fun a => contDiff_const.mul (((Phh_cd hε).comp hψc).mul (hoc a))
  have hO : IsOpen {g : Mat k r | ε / 2 < Gp g} := isOpen_lt continuous_const hGpc
  have heq : ∀ g' ∈ GV k r, g' ∈ {g : Mat k r | ε / 2 < Gp g} →
      (fun g' => C6.unitOf T (Gp g') (om g')) g' = Ut g' := by
    intro g' _ hg'
    have hp : 0 < Gp g' := by simp only [Set.mem_setOf_eq] at hg'; linarith
    funext a
    simp only [C6.unitOf, hUt, Phh, hψdef, Complex.ofReal_re, Pi.smul_apply, smul_eq_mul]
    rw [AdmissibleLieWords.hh, sc_one hε (le_of_lt hg'), one_mul, sqrt_div_eq hT hp]
    push_cast; ring
  rw [dLR_eq, Dw_congr_loc hlie hO heq g hg (by show ε / 2 < Gp g; linarith)]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (mul_nonneg hC₁0 hC₂0))) (pow_nonneg (gN_pos hg).le _))).2
  intro a
  have e1 : Dw w Ut g a = Dw w (fun g => Ut g a) g := by
    have := dw_clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) a) w hUtc
    exact (congrFun this g).symm
  rw [e1]
  have e2 : (fun g => Ut g a) = fun g => (Real.sqrt T : ℂ) • (Phh ε (ψ g) * om g a) := by
    funext g; simp [hUt, smul_eq_mul]
  rw [e2, Dw_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have hL := leibB g (C₁ * C₂ * gN g ^ ((r + 1) * (2 * i + 1))) w (fun g => Phh ε (ψ g)) (fun g => om g a)
    ((Phh_cd hε).comp hψc) (hoc a) (by
      intro w₁ w₂ hs
      have hlen := spl_len hs
      obtain ⟨h₁, h₂, _⟩ := hs
      have b1 := hC₁ w₁ (Adm_sub h₁ hwA) (by have := h₁.length_le; omega) g ⟨hg, hεg⟩
      have b2 := (hCo a w₂ (Adm_sub h₂ hwA) g hg).trans
        (mul_le_mul_of_nonneg_right (hCoa a) (pow_nonneg (gN_pos hg).le _))
      have hexp : (2 * r + 2 + 0) * w₁.length + (r + 1) ≤ (r + 1) * (2 * i + 1) := by
        have := h₁.length_le; rw [hwl] at this; nlinarith
      calc ‖Dw w₁ (fun g => Phh ε (ψ g)) g‖ * ‖Dw w₂ (fun g => om g a) g‖
          ≤ (C₁ * gN g ^ ((2 * r + 2 + 0) * w₁.length)) * (C₂ * gN g ^ (r + 1)) :=
            mul_le_mul b1 b2 (norm_nonneg _) (mul_nonneg hC₁0 (pow_nonneg (gN_pos hg).le _))
        _ = C₁ * C₂ * gN g ^ ((2 * r + 2 + 0) * w₁.length + (r + 1)) := by rw [pow_add]; ring
        _ ≤ C₁ * C₂ * gN g ^ ((r + 1) * (2 * i + 1)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (gN_ge_one hg) hexp) (mul_nonneg hC₁0 hC₂0))
  rw [hwl] at hL
  calc ‖Dw w (fun g => Phh ε (ψ g) * om g a) g‖ ≤ 2 ^ i * (C₁ * C₂ * gN g ^ ((r + 1) * (2 * i + 1))) := hL
    _ = 2 ^ i * (C₁ * C₂) * gN g ^ ((r + 1) * (2 * i + 1)) := by ring
end Formalism.FourierDecayAlt.P
