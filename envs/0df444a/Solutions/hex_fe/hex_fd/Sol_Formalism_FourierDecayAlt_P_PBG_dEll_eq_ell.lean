-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.dEll_eq_ell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:40:24.953658+00:00
-- url     : https://prove2.me/submissions/1c8a53d3-e922-4e13-a9d0-bd9977b7ec69

import Definitions.hex_d8.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Imports
import Definitions.hex_cf.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RightSingleRule_PatEntryZero
import Definitions.hex_93.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeadingTermVectorIdentity
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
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
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution (z' : Fin (2 * r + k + 1) → ℂ) (X : B.Mat k r) (hr : 1 ≤ r) :
    C3.dEll k r z' X hr = ell k r z' X := by
  unfold C3.dEll ell
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨r - 1, by omega⟩ : Fin r)),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨r - 1, by omega⟩ : Fin r))]
  rw [dif_neg (by simp; omega), dif_neg (by simp; omega), add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a ≠ ⟨r - 1, by omega⟩ := Finset.ne_of_mem_erase ha
  have : a.val + 1 < r := by
    have := a.isLt
    have : a.val ≠ r - 1 := fun e => ha' (Fin.ext e)
    omega
  rw [dif_pos this, dif_pos this]
end Formalism.FourierDecayAlt.P.PBG
