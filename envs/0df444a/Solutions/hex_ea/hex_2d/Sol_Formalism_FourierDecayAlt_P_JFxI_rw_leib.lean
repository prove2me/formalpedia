-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JFxI.rw_leib
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:01:05.257046+00:00
-- url     : https://prove2.me/submissions/d1d2c79b-db8e-4bad-bb06-e47c560d5090

import Definitions.hex_6a.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfExhaustOfAvgCutoff
import Definitions.hex_04.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointLeibnizExpansion
import Theorems.hex_96.hex_b7.Thm_P2M_Formalism_FourierDecayAlt_P_JFxI_ckOn_Rw__506400027688
import Theorems.hex_93.hex_4b.Thm_P2M_Formalism_FourierDecayAlt_P_JFxI_ckOn_Rw_top__bf100f7295c4
import Theorems.hex_0e.hex_cf.Thm_P2M_Formalism_FourierDecayAlt_P_JFxI_rdV_hasDerivAt__ecc5ddd54a31
import Theorems.hex_5f.hex_95.Thm_Formalism_FourierDecayAlt_P_JFxI_hasDerivAt_list_sum
import Theorems.hex_b1.hex_ad.Thm_Formalism_FourierDecayAlt_P_JFxI_splits_mem
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_67.hex_a0.Thm_Formalism_FourierDecayAlt_P_B4_ckOn_mono
import Theorems.hex_ab.hex_04.Thm_Formalism_FourierDecayAlt_P_B5_ckOn_mono
import Theorems.hex_b4.hex_50.Thm_Formalism_FourierDecayAlt_P_B5_curve_zero
import Theorems.hex_f9.hex_d5.Thm_Formalism_FourierDecayAlt_P_PositiveOrbitOpen_omPlus_open
import Theorems.hex_c8.hex_2e.Thm_Formalism_FourierDecayAlt_P_PositiveOrbitOpen_rdV_local
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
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
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll



set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JFxI
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.JFxI
theorem _root_.solution (z z' : Fin (2 * r + k + 1) → ℂ) (A : Mat k r → (E →L[ℂ] E)) (f : Mat k r → E) (N : ℕ)
    (hA : CkOn ⊤ (Om k r z z') A) (hf : CkOn (N : ℕ∞) (Om k r z z') f) :
    ∀ (w : List (Mat k r)), (∀ X ∈ w, inLie k r X) → w.length ≤ N → ∀ x ∈ Om k r z z',
      Rw w (fun y => A y (f y)) x = ((splits w).map fun uv => Rw uv.1 A x (Rw uv.2 f x)).sum := by
  intro w
  induction w with
  | nil => intro _ _ x _; simp [splits, Rw]
  | cons X w ih =>
    intro hw hlen x hx
    have hwL : ∀ Y ∈ w, inLie k r Y := fun Y hY => hw Y (List.mem_cons_of_mem _ hY)
    have hX : inLie k r X := hw X List.mem_cons_self
    have hlen' : w.length + 1 ≤ N := by simpa using hlen
    have hloc := PositiveOrbitOpen.rdV_local (f₁ := Rw w (fun y => A y (f y)))
      (f₂ := fun y => ((splits w).map fun uv => Rw uv.1 A y (Rw uv.2 f y)).sum) (PositiveOrbitOpen.omPlus_open z z')
      (fun y hy hyG => ih hwL (by omega) y ⟨hyG, hy⟩) hX x hx.2 hx.1
    change RdV X (Rw w (fun y => A y (f y))) x = _
    rw [hloc]
    have hd : HasDerivAt
        (fun t : ℝ => ((splits w).map fun uv =>
          Rw uv.1 A (x * NormedSpace.exp ((t : ℂ) • X)) (Rw uv.2 f (x * NormedSpace.exp ((t : ℂ) • X)))).sum)
        (((splits w).map fun uv => RdV X (Rw uv.1 A) x (Rw uv.2 f x) + Rw uv.1 A x (RdV X (Rw uv.2 f) x)).sum) 0 := by
      apply hasDerivAt_list_sum (splits w)
        (fun uv t => Rw uv.1 A (x * NormedSpace.exp ((t : ℂ) • X)) (Rw uv.2 f (x * NormedSpace.exp ((t : ℂ) • X))))
      intro uv huv
      obtain ⟨h1m, h2m, h2l⟩ := splits_mem w uv huv
      have h1 : HasDerivAt (fun t : ℝ => Rw uv.1 A (x * NormedSpace.exp ((t : ℂ) • X))) (RdV X (Rw uv.1 A) x) 0 :=
        rdV_hasDerivAt' (B5.ckOn_mono le_top (ckOn_Rw_top' hA uv.1 fun Y hY => hwL Y (h1m Y hY))) hx hx.1 hX
      have h2 : HasDerivAt (fun t : ℝ => Rw uv.2 f (x * NormedSpace.exp ((t : ℂ) • X))) (RdV X (Rw uv.2 f) x) 0 := by
        have hc := ckOn_Rw' hf uv.2 (fun Y hY => hwL Y (h2m Y hY)) 1 (by omega)
        exact rdV_hasDerivAt' (by exact_mod_cast hc) hx hx.1 hX
      have h1' : HasDerivAt (fun t : ℝ => ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
          (Rw uv.1 A (x * NormedSpace.exp ((t : ℂ) • X))))
          (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ (RdV X (Rw uv.1 A) x)) 0 :=
        (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 h1
      have h3 := h1'.clm_apply h2
      convert h3 using 1
      all_goals first | rfl | (rw [B5.curve_zero]; rfl)
    change deriv (fun t : ℝ => ((splits w).map fun uv =>
          Rw uv.1 A (x * NormedSpace.exp ((t : ℂ) • X)) (Rw uv.2 f (x * NormedSpace.exp ((t : ℂ) • X)))).sum) 0 = _
    rw [hd.deriv]
    simp only [splits, List.map_append, List.map_map, List.sum_append, List.sum_map_add]
    rfl
end Formalism.FourierDecayAlt.P.JFxI
