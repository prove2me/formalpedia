-- Prove2me | Theorems.hex_06.hex_08.Thm_Formalism_FourierDecayAlt_P_CutMP_StepB_stepB_ring
-- name    : Formalism.FourierDecayAlt.P.CutMP.StepB.stepB_ring
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:44:26.495178+00:00
-- url     : https://prove2.me/theorems/06086491-f0ce-5392-9d3c-988968334aea
-- title:
--   Step B: step B ring
-- statement:
--   The Step B construction uses the step B ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepBRules.lean#L146-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepBRules.lean#L146-L229

import Definitions.hex_5d.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPTop
import Definitions.hex_43.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QminorZero
import Definitions.hex_e0.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellMulVecBasis
import Definitions.hex_28.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedLocSec
import Definitions.hex_1f.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepBRules
import Theorems.hex_69.hex_e1.Thm_Formalism_FourierDecayAlt_P_A6x9_hb1
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.StepB
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx3 Formalism.FourierDecayAlt.P.WeylCellAction
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.StepB.stepB_ring {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} (E : Fin n → Fin n → A) (hE : GlRel E)
    {M : Type} [AddCommGroup M] [Module ℂ M] (Λ : A →ₗ[ℂ] M) (p0 p1 : Fin n) (h01 : p0 ≠ p1) (κ : ℂ)
    {t : ℕ} (a b : Fin (t + 2) → Fin n) (ha0 : a 0 = p0) (ha1 : a 1 = p1) (hb0 : b 0 = p0) (hb1 : b 1 = p1)
    (haR : ∀ m : Fin (t + 2), 2 ≤ m.val → a m ≠ p0)
    (hbR : ∀ m : Fin (t + 2), 2 ≤ m.val → b m ≠ p0)
    (hL0 : ∀ m : Fin (t + 2), 2 ≤ m.val → ∀ X, Λ (E (a m) p0 * X) = 0)
    (hL1 : ∀ X, Λ (E p1 p0 * X) = κ • Λ X)
    (hR0 : ∀ m : Fin (t + 2), 2 ≤ m.val → ∀ X, Λ (X * E p0 (b m)) = 0)
    (hR1 : ∀ X, Λ (X * E p0 p1) = Λ X) (u : ℂ) :
    Λ (qminor E a b u) = Λ (Tm E u p0 p0 * qminor E (a ∘ Fin.succ) (b ∘ Fin.succ) (u - 1)) -
      κ • Λ (qminor E (fun j : Fin t => a ⟨j.val + 2, by omega⟩) (fun j : Fin t => b ⟨j.val + 2, by omega⟩)
        (u - 1 - 1)) := by sorry
