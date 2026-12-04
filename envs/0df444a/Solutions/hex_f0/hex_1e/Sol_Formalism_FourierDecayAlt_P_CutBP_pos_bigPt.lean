-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.pos_bigPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:46:49.881478+00:00
-- url     : https://prove2.me/submissions/4310d2ca-1a2b-45e9-8e6d-7c03d5e2b0a6

import Definitions.hex_3f.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFApxDom
import Definitions.hex_bd.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFApxDomThQ
import Definitions.hex_f1.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DominatedL2OperatorBoundHolds
import Definitions.hex_73.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DominatedL2TruncationBoundHolds
import Theorems.hex_01.hex_9f.Thm_Formalism_FourierDecayAlt_P_B2x9_swap
import Theorems.hex_a0.hex_a5.Thm_Formalism_FourierDecayAlt_P_CutBP_Gp_bigPt_eq
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (p : KB.Pl P Wp Wq) (c : Fin (P.r + 1) → ℂ) (hG : 0 < TBB.Gp p (TBB.bigPt P.r c)) :
    (∀ a, c a ≠ 0) ∧
      ((fun j => c j.castSucc), c (Fin.last P.r)) ∈ JF.QDom P.k P.r p.T.base.z p.T.base.z' := by
  have hG' := hG
  rw [Gp_bigPt_eq] at hG'
  have hTT : 0 < TBB.TTp p := mul_pos p.T.base.T_pos p.T.base.T'_pos
  rw [Fin.prod_univ_castSucc c, Complex.normSq_mul] at hG'
  have ha0 : 0 ≤ Complex.normSq (∏ i : Fin P.r, c i.castSucc) := Complex.normSq_nonneg _
  have hfac : Complex.normSq (∏ i : Fin P.r, c i.castSucc) * Complex.normSq (c (Fin.last P.r)) -
      TBB.TTp p * Complex.normSq (∏ i : Fin P.r, c i.castSucc)
      = Complex.normSq (∏ i : Fin P.r, c i.castSucc) * (Complex.normSq (c (Fin.last P.r)) - TBB.TTp p) := by ring
  rw [hfac] at hG'
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hG' with ⟨hapos, hb⟩ | ⟨hneg, -⟩
  swap
  · exact absurd ha0 (not_le.mpr hneg)
  have hne' : ∀ i : Fin P.r, c i.castSucc ≠ 0 := by
    intro i hi
    apply hapos.ne'
    rw [Complex.normSq_eq_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  have hlast : c (Fin.last P.r) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hb
    linarith
  refine ⟨fun a => ?_, ⟨hne', ?_⟩⟩
  · induction a using Fin.lastCases with
    | last => exact hlast
    | cast i => exact hne' i
  · show TBB.TTp p < Complex.normSq (c (Fin.last P.r))
    linarith
end Formalism.FourierDecayAlt.P.CutBP
