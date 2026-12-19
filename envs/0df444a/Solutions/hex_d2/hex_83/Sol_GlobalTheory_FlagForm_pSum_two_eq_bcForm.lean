-- Prove2me | solution 1 for GlobalTheory.FlagForm.pSum_two_eq_bcForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T14:24:55.217682+00:00
-- url     : https://prove2.me/submissions/7b1647c1-db54-46d6-915a-7b04a1e1cbb8

import Mathlib
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_71.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapAtMonomial
import Definitions.hex_b8.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarFlagZ
import Definitions.hex_f2.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HhPowerSumEqBoundaryForm
import Theorems.hex_0c.hex_43.Thm_GlobalTheory_FlagAnti_eq_formDeg_of_swap
import Theorems.hex_32.hex_53.Thm_GlobalTheory_FlagSwapDefect_swap_defect
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.Published Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagForm
namespace GlobalTheory.FlagForm
theorem _root_.solution : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.Published.ArDegree → ArCalc → RegularAlteration → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (hh : Pol ι N →ₗ[ℝ] ℝ), GlobalTheory.FlagZ.IsHh ι N hh → ∀ (τ : ι) (Q : Pol ι N), hh (pSum τ 2 * Q) = formDeg (bcForm τ * toForm Q) := by
  intro hP hD hA hR ι _ _ N hh hHh τ Q
  exact GlobalTheory.FlagAnti.eq_formDeg_of_swap hh hHh τ
    (GlobalTheory.FlagSwapDefect.swap_defect hA hR hP hD ι N hh hHh τ) Q
end GlobalTheory.FlagForm
