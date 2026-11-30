-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCTx5.wordOK_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:55:01.971156+00:00
-- url     : https://prove2.me/submissions/a46eace2-c0ee-4938-835e-5f20265db398

import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_83.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelTransfer_SecondCapelliMinorLevel
import Definitions.hex_d0.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelLiftBasics_LevelGroupUnitaryHermitian
import Definitions.hex_4f.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelImageArithmetic_GlevImageOf
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Theorems.hex_a9.hex_06.Thm_Formalism_FourierDecayAlt_P_JCTx5_xC_ne
import Theorems.hex_44.hex_05.Thm_Formalism_FourierDecayAlt_P_JCTx5_qC_ne
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_70.hex_f0.Thm_Formalism_FourierDecayAlt_P_Mx6_xC_ne
import Theorems.hex_1d.hex_e8.Thm_Formalism_FourierDecayAlt_P_Mx9_qC_ne
import Theorems.hex_36.hex_b4.Thm_Formalism_FourierDecayAlt_P_Mx9_xC_ne
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ec.hex_47.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_inv
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCTx5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.JCTx5
theorem _root_.solution {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ) (π : Mx P.k P.r → (Wp →L[ℂ] Wp))
    (π' : Mx P.k P.r → (Wq →L[ℂ] Wq)) (st : Formalism.FourierDecayAlt.Fr.Start (Pr (RadSp P.k P.r z z' π π'))) (l0 : ℕ)
    (hOK : P.OK) (hl1 : 1 ≤ l0) (hlk : l0 ≤ P.k) (hq : st.q = M.qC P)
    (hinv : st.inv = {Y | ∀ ρ : M.Ty P, M.xC P ρ Y ≠ 0}) (w : List Formalism.FourierDecayAlt.C.Letter)
    (hcut : ∀ a : Fin w.length, I.OnCut P.u P.u' l0 (w.get a).2)
    (hsep : ∀ a b : Fin w.length, a ≠ b → 2 < |(w.get a).2 - (w.get b).2|) :
    Formalism.FourierDecayAlt.P5.WordOK P z z' π π' st l0 (Formalism.FourierDecayAlt.D.positionted w) := by
  have hmem : ∀ x ∈ Formalism.FourierDecayAlt.D.positionted w, ∃ a : Fin w.length,
      x = (⟨(w.get a).1, a, ((w.get a).2 : ℂ)⟩ : Formalism.FourierDecayAlt.Wd.Letter ℂ (Fin w.length)) := by
    intro x hx
    unfold Formalism.FourierDecayAlt.D.positionted at hx
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hx
    exact ⟨a, rfl⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold Formalism.FourierDecayAlt.D.positionted
    rw [List.map_ofFn]
    exact List.nodup_ofFn.2 (fun a b h => h)
  · intro x hx
    obtain ⟨a, rfl⟩ := hmem x hx
    simp
  · intro x hx
    obtain ⟨a, rfl⟩ := hmem x hx
    have hc := hcut a
    have hx : ∀ e : ℝ, -1 ≤ e → e ≤ 1 → ∀ ρ, M.xC P ρ (((w.get a).2 + e : ℝ) : ℂ) ≠ 0 :=
      fun e h1 h2 ρ => xC_ne P hOK l0 hl1 hlk _ hc e h1 h2 ρ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hinv]; intro ρ; simpa using hx 0 (by norm_num) (by norm_num) ρ
    · rw [hinv]; intro ρ; simpa using hx 1 (by norm_num) (by norm_num) ρ
    · rw [hinv]; intro ρ; simpa [sub_eq_add_neg] using hx (-1) (by norm_num) (by norm_num) ρ
    · rw [hq]; simpa using qC_ne P hOK l0 hl1 hlk _ hc 0 (by norm_num) (by norm_num)
    · rw [hq]; simpa [sub_eq_add_neg] using qC_ne P hOK l0 hl1 hlk _ hc (-1) (by norm_num) (by norm_num)
  · unfold Formalism.FourierDecayAlt.D.positionted
    rw [List.pairwise_ofFn]
    intro a b hab n hn h
    have h' : ((w.get a).2 : ℂ) - ((w.get b).2 : ℂ) = (n : ℂ) := h
    have h1 : (w.get a).2 - (w.get b).2 = (n : ℝ) := by exact_mod_cast h'
    have h2 : |(n : ℝ)| ≤ 2 := by exact_mod_cast hn
    have := hsep a b (ne_of_lt hab)
    rw [h1] at this
    linarith
  · intro x hx
    obtain ⟨a, rfl⟩ := hmem x hx
    exact ⟨by simp, by simpa using hcut a⟩
  · unfold Formalism.FourierDecayAlt.D.positionted
    rw [List.pairwise_ofFn]
    intro a b hab
    simpa using hsep a b (ne_of_lt hab)
end Formalism.FourierDecayAlt.P.JCTx5
