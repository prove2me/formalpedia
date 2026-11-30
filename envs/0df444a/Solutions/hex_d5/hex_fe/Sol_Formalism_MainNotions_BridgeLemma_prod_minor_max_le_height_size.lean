-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.prod_minor_max_le_height_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:34:38.247041+00:00
-- url     : https://prove2.me/submissions/953fedcd-917f-4d29-9fa0-9774a640c471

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
import Theorems.hex_94.hex_81.Thm_Formalism_MainNotions_BridgeLemma_minor_factor_le_size_volume
import Theorems.hex_f5.hex_1f.Thm_Formalism_HermitianLatticeCounting_P_prodMaxLeProdMaxDiv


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Finset
variable (D : D7) (large₂ : SizeData₂ D)
variable {D}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (H : ℝ) (hH : 1 ≤ H) (zs zs' : D.what₂.Tau → Fin (2 * D.R.rS + D.R.k + 1) → ℂ)
    (γs : D.what₂.Tau → MatKR D.R.k D.R.rS) (l : ℕ) :
    ∏ τ, max 1 ‖DminN (zs τ) (zs' τ) (γs τ) l‖ ≤ H ^ D.R.f * ∏ τ, sizeV H (zs τ) (zs' τ) (γs τ) := by
  have h := Formalism.HermitianLatticeCounting.P.prodMaxLeProdMaxDiv D.what₂.Tau (fun τ => ‖DminN (zs τ) (zs' τ) (γs τ) l‖) H hH
    (fun _ => norm_nonneg _)
  rw [D.what₂.card_Tau] at h
  refine le_trans h (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Finset.prod_le_prod (fun _ _ => le_trans zero_le_one (le_max_left _ _))
    (fun τ _ => minor_factor_le_size_volume H _ _ _ l)
end Formalism.MainNotions.BridgeLemma
