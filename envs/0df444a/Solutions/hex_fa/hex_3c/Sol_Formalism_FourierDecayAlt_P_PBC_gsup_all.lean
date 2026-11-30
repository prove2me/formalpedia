-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBC.gsup_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:31:00.950072+00:00
-- url     : https://prove2.me/submissions/7461e6ed-9566-4e70-9936-834e4b420fe4

import Definitions.hex_ba.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermStep
import Definitions.hex_de.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCFinal
import Theorems.hex_bd.hex_aa.Thm_Formalism_FourierDecayAlt_P_PBC_gsup_succ
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_98.hex_25.Thm_Formalism_FourierDecayAlt_P_PBC_gsup_one
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]
namespace Formalism.FourierDecayAlt.P.PBC
theorem _root_.solution (S : C.HidaSetting E Wp Wq) (hpos : C.ThmPPos S) (hI : KB.IntAll S) (hg : 0 < S.g)
    (X : ℕ → Fin S.f → ℝ) (hW : ∀ v, KB.WaveLoc S v fun i => X i v)
    (Λ : ℕ → ℕ → Fin S.f → ℝ) (hLL : ∀ v, KB.LiftLoc S v fun b s => Λ b s v) (hGL : ∀ v, KB.GermLoc S v)
    (hΛ : ∀ b s, 1 ≤ b → 1 ≤ s → b + s ≤ S.G.r + 1 → ∀ v, 0 ≤ Λ b s v ∧ Λ b s v ≤ thr S b (s + 1) v)
    (ε : ℝ) (hε : 0 < ε) (b : ℕ) (hb : 1 ≤ b)
    (hX : b ≤ S.G.r + 1 → ∀ v, 0 ≤ X b v ∧ X b v ≤ thr S b 1 v)
    (Cs : ℝ) (hCs1 : 1 ≤ Cs) (hCs : SumBound S.f Cs) (B : ℝ) (hB1 : 1 ≤ B)
    (hSz : ∀ n, 1 ≤ n → ∃ R : ℝ, 0 < R ∧
      (∏ _v : Fin S.f, KB.dlB S b n) * (∏ v, Cs * (1 + (R * thr S b n v / S.g) ^ 2)) / R ^ (2 * S.f) ≤
        B ^ S.f * S.base.vol b n)
    (hvol : ∀ n, 0 ≤ S.base.vol b n) :
    ∀ n, 1 ≤ n → b + n ≤ S.G.r + 1 →
      ∃ P, 0 ≤ P ∧ P ≤ B ^ (S.f * n) * ∏ m ∈ Finset.Ico 1 (n + 1), S.base.vol b m ∧ GSup S ε b n P := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro hbn
    obtain ⟨R, hR, hRB⟩ := hSz 1 le_rfl
    obtain ⟨P, hP0, hPle, hP⟩ := gsup_one S hg hpos hI X hW ε hε b hb (by omega) (hX (by omega)) Cs hCs1 hCs
      B R hR hRB
    refine ⟨P, hP0, ?_, hP⟩
    simpa using hPle
  | succ n hn ih =>
    intro hbn
    obtain ⟨P', hP'0, hP'le, hP'⟩ := ih (by omega)
    obtain ⟨R, hR, hRB⟩ := hSz (n + 1) (by omega)
    have hΛ0 : ∀ b s, 1 ≤ b → 1 ≤ s → b + s ≤ S.G.r + 1 → ∀ v, 0 ≤ Λ b s v :=
      fun b s hb hs hbs v => (hΛ b s hb hs hbs v).1
    have hΛt : ∀ v, 0 ≤ Λ b (n + 1 - 1) v ∧ Λ b (n + 1 - 1) v ≤ thr S b (n + 1) v := by
      intro v
      have := hΛ b n hb hn (by omega) v
      simpa using this
    have hP'' : GSup S ε b (n + 1 - 1) P' := by simpa using hP'
    obtain ⟨P, hP0, hPle, hP⟩ := gsup_succ S hpos hI hg Λ hLL hGL hΛ0 ε hε (n + 1) (by omega) b hb (by omega)
      hΛt P' hP'' hP'0 Cs hCs1 hCs B R hR hRB
    refine ⟨P, hP0, hPle.trans ?_, hP⟩
    rw [Finset.prod_Ico_succ_top (by omega), mul_add, mul_one, pow_add]
    have hBf : 0 ≤ B ^ S.f := pow_nonneg (by linarith) _
    have hv := hvol (n + 1)
    calc B ^ S.f * S.base.vol b (n + 1) * P' ≤ B ^ S.f * S.base.vol b (n + 1) *
        (B ^ (S.f * n) * ∏ m ∈ Finset.Ico 1 (n + 1), S.base.vol b m) :=
          mul_le_mul_of_nonneg_left hP'le (mul_nonneg hBf hv)
      _ = _ := by ring
end Formalism.FourierDecayAlt.P.PBC
