-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.local_loss_mono_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:34:23.599507+00:00
-- url     : https://prove2.me/submissions/6ebfa17d-fbda-4f51-a490-16860bf6a037

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Theorems.hex_83.hex_af.Thm_Formalism_MainNotions_BridgeLemma_one_le_foldr_max_alt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Formalism.HermitianLatticeCounting.LatticeSumBounds
open scoped InnerProductSpace
variable {k r : ℕ} (b : ℝ) (m : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (γ : MatKR k r) (p : Point ℂ (r + 1))
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (hb : 1 ≤ b) {Ca C : ℝ} (hCa : 0 ≤ Ca) (h : Ca ≤ C) :
    lossP b Ca m z z' γ p ≤ lossP b C m z z' γ p := by
  unfold lossP
  have hM := one_le_foldr_max_alt ((ptBlockEnds p).map fun l => max 1 ‖DminN z z' γ l‖⁻¹)
  have h1 : b ^ (Ca * (m : ℝ)) ≤ b ^ (C * (m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hb (by gcongr)
  have h0 : 1 ≤ b ^ (Ca * (m : ℝ)) := Real.one_le_rpow hb (by positivity)
  refine (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right h1 (by linarith)) (by positivity)).trans ?_
  refine Real.rpow_le_rpow_of_exponent_le ?_ (by gcongr)
  exact one_le_mul_of_one_le_of_one_le (h0.trans h1) hM
end Formalism.MainNotions.BridgeLemma
