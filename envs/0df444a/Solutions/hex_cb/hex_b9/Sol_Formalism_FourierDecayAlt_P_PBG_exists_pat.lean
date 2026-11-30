-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.exists_pat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:40:27.214897+00:00
-- url     : https://prove2.me/submissions/96aa5f75-15c4-4446-85b8-ac541be8508a

import Definitions.hex_d8.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Imports
import Definitions.hex_cf.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RightSingleRule_PatEntryZero
import Definitions.hex_93.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeadingTermVectorIdentity
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_13.hex_78.Thm_Formalism_FourierDecayAlt_Q_QRR_pat_single
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.pe_val
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.ps_val
attribute [local simp] NFOne.sg_val



set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
open Formalism.FourierDecayAlt.Q.QRR
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution (p q : Fin (2 * r + k + 1)) (h : C3.InNp k r p q) :
    ∃ l : Fin r, Pat k r l (Matrix.single p q (1 : ℂ)) := by
  obtain ⟨hpq, hW⟩ := h
  have hq := q.isLt
  by_cases hp : p.val < r
  · by_cases hq2 : q.val ≤ 2 * r + k - p.val
    · exact ⟨⟨p.val, hp⟩, pat_single _ p q 1 (Or.inl ⟨rfl, hpq, hq2⟩)⟩
    · refine ⟨⟨2 * r + k - q.val, by omega⟩, pat_single _ p q 1 (Or.inr ⟨by simp; omega, by simp; omega, by simp; omega⟩)⟩
  · have hq3 : r + k < q.val := by
      by_contra hc
      exact hW ⟨by omega, by omega, by omega, by omega⟩
    refine ⟨⟨2 * r + k - q.val, by omega⟩, pat_single _ p q 1 (Or.inr ⟨by simp; omega, by simp; omega, by simp; omega⟩)⟩
end Formalism.FourierDecayAlt.P.PBG
