-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBB.waveV_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:07:40.616052+00:00
-- url     : https://prove2.me/submissions/8b249c4d-45f5-4746-8e15-5f8d68e83418

import Definitions.hex_c5.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBStmt
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_08.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JointInstanceTheoremA
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Theorems.hex_5a.hex_aa.Thm_Formalism_FourierDecayAlt_P_PBB_blockPSD_pull
import Theorems.hex_86.hex_f6.Thm_Formalism_FourierDecayAlt_P_PBB_block_schur
import Theorems.hex_38.hex_42.Thm_Formalism_FourierDecayAlt_P_PBB_len_le_cnt
import Theorems.hex_8e.hex_48.Thm_Formalism_FourierDecayAlt_P_PBB_isProb_prod
import Theorems.hex_db.hex_cc.Thm_Formalism_FourierDecayAlt_P_PBB_locProb_single
import Theorems.hex_65.hex_6a.Thm_Formalism_FourierDecayAlt_P_PBB_prod_univ_ite
import Theorems.hex_f6.hex_eb.Thm_Formalism_FourierDecayAlt_P_PBB_rhs_eval
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_8e.hex_46.Thm_Formalism_FourierDecayAlt_P_JCx1_needs_ptSize_loc
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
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
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBB
open Finset Filter Topology NumberField MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]
namespace Formalism.FourierDecayAlt.P.PBB
theorem _root_.solution (S : C.HidaSetting E Wp Wq) (X : ℕ → Fin S.f → ℝ) (hW : ∀ v, KB.WaveLoc S v fun i => X i v)
    (ε : ℝ) (hε : 0 < ε) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ S.G.r + 1) (w : S.W)
    (hcnt : S.base.cnt w + C.Kst ≤ S.Ntop) :
    ∃ θ : Finset (Fin S.f) → S.W → ℝ, (∀ A, TB.IsProb (S.base.Wb (S.base.cnt w + C.Kst)) (θ A)) ∧
      ∀ Y : Finset (TB.Pt E), (∀ h ∈ Y, TB.level h = i - 1) → ∀ κ, TB.PSDOn Y κ →
        ∀ (L : Fin S.f → ℂ) (A : Finset (Fin S.f)),
          (∏ v ∈ A, ‖L v‖ ^ C.Kst) * ‖KB.NhatV S ε i w Y κ L‖ ≤
            (∏ v ∈ A, X i v ^ C.Kst) *
              ∑ w' ∈ S.base.Wb (S.base.cnt w + C.Kst), θ A w' * S.base.N0 ε (i - 1) w' Y κ := by
  have hlen : ∀ v, (w.1 v).length + C.Kst ≤ S.Ntop := fun v => by have := len_le_cnt S w v; omega
  have H := fun v => hW v i hi1 hi2 (w.1 v) ⟨w, rfl⟩ (hlen v)
  choose Up θp Um θm hUp hUm hblk using H
  have hwid : ∀ v, (w.1 v).length + C.Kst ≤ S.base.cnt w + C.Kst := fun v => by
    have := len_le_cnt S w v; omega
  have hUp' : ∀ v, KB.LocProb S v (S.base.cnt w + C.Kst) (Up v) (θp v) := fun v =>
    ⟨(hUp v).1, fun a ha => ⟨((hUp v).2 a ha).1, le_trans ((hUp v).2 a ha).2 (hwid v)⟩⟩
  have hUm' : ∀ v, KB.LocProb S v (S.base.cnt w + C.Kst) (Um v) (θm v) := fun v =>
    ⟨(hUm v).1, fun a ha => ⟨((hUm v).2 a ha).1, le_trans ((hUm v).2 a ha).2 (hwid v)⟩⟩
  let U : Bool → Finset (Fin S.f) → Fin S.f → Finset (List C.Letter) := fun sg A v =>
    if v ∈ A then (if sg then Up v else Um v) else {w.1 v}
  let th : Bool → Finset (Fin S.f) → Fin S.f → List C.Letter → ℝ := fun sg A v =>
    if v ∈ A then (if sg then θp v else θm v) else fun a => if a = w.1 v then 1 else 0
  have hU : ∀ sg A v, KB.LocProb S v (S.base.cnt w + C.Kst) (U sg A v) (th sg A v) := by
    intro sg A v
    by_cases hv : v ∈ A
    · cases sg
      · simp only [U, th, hv, if_true, Bool.false_eq_true, if_false]; exact hUm' v
      · simp only [U, th, hv, if_true]; exact hUp' v
    · simp only [U, th, hv, if_false]; exact locProb_single S w v _ (by omega)
  have hP : ∀ sg A, TB.IsProb (S.base.Wb (S.base.cnt w + C.Kst)) (fun w' : S.W => ∏ v, th sg A v (w'.1 v)) :=
    fun sg A => isProb_prod S _ hcnt (U sg A) (th sg A) (hU sg A)
  refine ⟨fun A w' => ((∏ v, th true A v (w'.1 v)) + ∏ v, th false A v (w'.1 v)) / 2, fun A => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hP true A
    obtain ⟨g1, g2, g3⟩ := hP false A
    refine ⟨fun a => by have := h1 a; have := g1 a; dsimp only; positivity, fun a ha => ?_, ?_⟩
    · simp only [h2 a ha, g2 a ha]; norm_num
    · rw [← Finset.sum_div, Finset.sum_add_distrib, h3, g3]; norm_num
  intro Y hY κ hκ L A
  have hYv : ∀ v, ∀ h ∈ Y.image (C.loc (S.σ v)), D.ptSize h = i - 1 := by
    intro v h hh
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hh
    rw [Formalism.FourierDecayAlt.P.JCx1.needs.ptSize_loc]
    exact hY p hp
  let sc : Fin S.f → ℝ := fun v => if v ∈ A then X i v ^ C.Kst else 1
  let aK : Bool → Fin S.f → C.LPt → C.LPt → ℂ := fun sg v p q =>
    (sc v : ℂ) * ∑ a ∈ U sg A v, (th sg A v a : ℂ) * KB.gN S v ε (i - 1) a p q
  have haK : ∀ sg v, (aK sg v) = if v ∈ A then (fun p q => ((X i v ^ C.Kst : ℝ) : ℂ) *
      KB.mix S v ε (i - 1) (if sg then Up v else Um v) (if sg then θp v else θm v) p q)
      else KB.gN S v ε (i - 1) (w.1 v) := by
    intro sg v
    funext p q
    by_cases hv : v ∈ A
    · cases sg <;> simp [aK, sc, U, th, hv, KB.mix]
    · simp [aK, sc, U, th, hv]
  have hc : ∀ v, ∃ c : ℂ, ‖c‖ = (if v ∈ A then ‖L v‖ ^ C.Kst else 1) ∧
      KB.BlockPSD (Y.image (C.loc (S.σ v))) (Y.image (C.loc (S.σ v))) (aK true v)
        (fun p q => c * KB.hatB S v ε i 1 (w.1 v) (L v) p q) (aK false v) := by
    intro v
    by_cases hv : v ∈ A
    · obtain ⟨-, u, hu, hB⟩ := hblk v ε hε (L v) (Y.image (C.loc (S.σ v))) (hYv v)
      refine ⟨u * L v ^ C.Kst, by simp [hv, hu, norm_pow], ?_⟩
      rw [haK true v, haK false v]
      simp only [hv, if_true, Bool.false_eq_true, if_false]
      exact hB
    · obtain ⟨hB0, -⟩ := hblk v ε hε (L v) (Y.image (C.loc (S.σ v))) (hYv v)
      refine ⟨1, by simp [hv], ?_⟩
      rw [haK true v, haK false v]
      simp only [hv, if_false, one_mul]
      exact hB0
  choose c hcn hcB using hc
  have hS := block_schur Y κ hκ (fun v p q => aK true v (C.loc (S.σ v) p) (C.loc (S.σ v) q))
    (fun v p q => c v * KB.hatB S v ε i 1 (w.1 v) (L v) (C.loc (S.σ v) p) (C.loc (S.σ v) q))
    (fun v p q => aK false v (C.loc (S.σ v) p) (C.loc (S.σ v) q))
    (fun v => blockPSD_pull Y (C.loc (S.σ v)) _ _ _ (hcB v))
  have hL : ∑ p ∈ Y, ∑ q ∈ Y, κ p q * ∏ v, (c v * KB.hatB S v ε i 1 (w.1 v) (L v) (C.loc (S.σ v) p)
      (C.loc (S.σ v) q)) = (∏ v, c v) * KB.NhatV S ε i w Y κ L := by
    simp only [KB.NhatV, Finset.prod_mul_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  have hcp : ‖∏ v, c v‖ = ∏ v ∈ A, ‖L v‖ ^ C.Kst := by
    rw [norm_prod, Finset.prod_congr rfl (fun v _ => hcn v)]
    convert prod_univ_ite (R := ℝ) A (fun v => ‖L v‖ ^ C.Kst) using 3
  have hi : i - 1 ≤ S.G.r + 1 := by omega
  have hR : ∀ sg, (∑ p ∈ Y, ∑ q ∈ Y, κ p q * ∏ v, aK sg v (C.loc (S.σ v) p) (C.loc (S.σ v) q)).re =
      (∏ v ∈ A, X i v ^ C.Kst) * ∑ w' ∈ S.base.Wb (S.base.cnt w + C.Kst),
        (∏ v, th sg A v (w'.1 v)) * S.base.N0 ε (i - 1) w' Y κ := by
    intro sg
    rw [rhs_eval S ε i hi Y κ _ hcnt (U sg A) (th sg A) (hU sg A) sc]
    congr 1
    convert prod_univ_ite (R := ℝ) A (fun v => X i v ^ C.Kst) using 3
  try dsimp only at hS
  rw [hL, norm_mul, hcp, hR true, hR false] at hS
  refine hS.trans (le_of_eq ?_)
  rw [← mul_add, mul_div_assoc, ← Finset.sum_add_distrib, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun w' _ => ?_
  ring
end Formalism.FourierDecayAlt.P.PBB
