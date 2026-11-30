-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBB.gN_psd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:10:09.468256+00:00
-- url     : https://prove2.me/submissions/a2c90f1b-e52f-43ed-8305-86957db7f3ab

import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Definitions.hex_cd.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBLiftV
import Theorems.hex_e6.hex_bb.Thm_Formalism_FourierDecayAlt_P_PBB_psd_congr
import Theorems.hex_b1.hex_db.Thm_Formalism_FourierDecayAlt_P_PBB_sizeAt_nonneg
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Jx7_psd_congr
import Theorems.hex_fe.hex_a8.Thm_Formalism_FourierDecayAlt_P_diagonal_scaling


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
theorem _root_.solution (S : C.HidaSetting E Wp Wq) (hpos : C.ThmPPos S) (v : Fin S.f) (ε : ℝ) (hε : 0 < ε) (j : ℕ)
    (hj : j ≤ S.G.r + 1) (w : S.W) (Z : Finset C.LPt) : TB.PSDOn Z (KB.gN S v ε j (w.1 v)) := by
  have h0 := hpos v ε hε j hj w Z
  have h1 := Formalism.FourierDecayAlt.P.diagonal_scaling C.LPt Z _ (fun _ => (√(S.sizeAt v (w.1 v)))⁻¹) h0
  refine psd_congr Z _ _ (fun x _ y _ => ?_) h1
  unfold KB.gN
  have hs := sizeAt_nonneg S v (w.1 v)
  have e : (((√(S.sizeAt v (w.1 v)))⁻¹ : ℝ) : ℂ) * (((√(S.sizeAt v (w.1 v)))⁻¹ : ℝ) : ℂ) =
      ((S.sizeAt v (w.1 v) : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hs, Complex.ofReal_inv]
  rw [e, div_eq_mul_inv, mul_comm]
end Formalism.FourierDecayAlt.P.PBB
