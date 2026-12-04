-- Prove2me | Theorems.hex_48.hex_3f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_almostIsom_of_growth_6aa90fcf590f
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_almostIsom_of_growth_6aa90fcf590f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:04:32.374488+00:00
-- url     : https://prove2.me/theorems/483f052f-4204-53fa-873f-18cc038c59e9
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Growth almost Isom of growth 6aa90fcf590f: P2 M Global Theory Companion Theory Hypotheses  HCA Growth almost Isom of growth 6aa90fcf590f
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Growth almost Isom of growth 6aa90fcf590f construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Growth almost Isom of growth 6aa90fcf590f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AlmostIsomOfGrowth.lean#L196-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AlmostIsomOfGrowth.lean#L196-L320

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_c9.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NormExpSubOneSubLe
import Definitions.hex_b7.hex_df.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_HsInnerSelfEqSumSq
import Definitions.hex_d4.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AlmostIsomOfGrowth
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Growth
open MeasureTheory GroundTheory.Heights₂.Theta.SecondKind

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_almostIsom_of_growth_6aa90fcf590f {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
    (hrep : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) π) (hc : ∀ v, ContinuousOn (fun g => π g v) (UJset ε))
    (hg : ∃ C b : ℝ, 0 < C ∧ 0 ≤ b ∧ ∀ g ∈ UJset ε, ∀ x, ‖π g x‖ ≤ C * wt g ^ b * ‖x‖)
    (hv : ∃ b : ℝ, 0 ≤ b ∧ ∀ b' : ℝ, b ≤ b' →
      MeasureTheory.Integrable (fun g : UJ ε => wt (uMat g) ^ (-b')) (Formalism.REAL.muG ε).inv) :
    AlmostIsom (UJset ε) π := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Growth».«almostIsom_of_growth» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_almostIsom_of_growth_6aa90fcf590f
