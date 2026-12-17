-- Prove2me | solution 1 for GlobalTheory.T.weighted_sum_log_rootNorm_eq_neg_log_pairWeightNormSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:18:01.012552+00:00
-- url     : https://prove2.me/submissions/d0f10ff3-76e9-4b5e-ba32-30717bc42edc

import Mathlib
import Definitions.hex_62.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockGramDeterminantBounds
import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_8c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGram
import Definitions.hex_38.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockGramDeterminantBoundsStatement
import Theorems.hex_f3.hex_bc.Thm_GlobalTheory_HodgeLocGeo_Pointwise_pointwise
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open GlobalTheory.HodgeLocGeo
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {T : Type} [Fintype T] {ι : Type} [Fintype ι] {N j : ℕ} (hpq : j + (N - j) = N)
    (Zm : T → (ι → ℂ) → Matrix (Fin j) (Fin (N - j)) ℂ) (GW : T → (ι → ℂ) → Matrix (Fin j) (Fin j) ℂ)
    (GΩ : T → (ι → ℂ) → Matrix (Fin (N - j)) (Fin (N - j)) ℂ) (cW cΩ : T → ℝ) (v : ι → ℂ),
    (∀ τ, 0 < cW τ) → (∀ τ, 0 < cΩ τ) → (∀ τ, (1 - (Zm τ v)ᴴ * Zm τ v).PosDef) → (∀ τ, IsUnit (GW τ v).det) →
    (∀ τ, IsUnit (GΩ τ v).det) → ∀ u : T → Fin N → ℝ,
    ∑ x : T × Fin N, u x.1 x.2 * (Real.log (rootNorm N j (cW x.1) (cΩ x.1) (GW x.1 v) (GΩ x.1 v) (Zm x.1 v) x.2) / 2) =
      -Real.log (GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram.pairWeightNormSq (p := fun _ => j) (q := fun _ => N - j)
          (fun τ x => (cW τ : ℂ) • GlobalTheory.HermFrame.quotGram (modelHodgeGram (Zm τ x)))
          (fun τ x => (((cΩ τ)⁻¹ : ℝ) : ℂ) • -GlobalTheory.HermFrame.subGram (modelHodgeGram (Zm τ x))) id
          (fun τ x => (GW τ x)ᵀ) (fun τ x => ((GΩ τ x).submatrix Fin.rev id)⁻¹)
          (fun τ k => u τ (Fin.cast hpq k)) v) / 2 := by
  first | exact @GlobalTheory.HodgeLocGeo.Pointwise.pointwise | exact GlobalTheory.HodgeLocGeo.Pointwise.pointwise | (intros; apply GlobalTheory.HodgeLocGeo.Pointwise.pointwise <;> assumption)
end _root_.GlobalTheory.T
