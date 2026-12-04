-- Prove2me | solution 1 for Formalism.MainStatements.RankOne.rpow_neg_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:54:33.587009+00:00
-- url     : https://prove2.me/submissions/fb1d6a8c-c69b-4584-918a-95f8f48e85b2

import Definitions.hex_48.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_CellConvergence
import Definitions.hex_27.hex_dc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SLemOm
import Definitions.hex_bd.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnipotentRadicalContracting
import Definitions.hex_af.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LUFactorOrbitBounds
import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_ad.hex_a1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_FlipOneTwo
import Definitions.hex_5b.hex_7d.Def_CompanionTheory_AutomorphicTheory_RankOneTori_RpowNegLe
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Pv.AmpDDPf Formalism.MainNotions.S.Pv.AmpDDPf.CC Formalism.FourierDecayAlt
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainStatements Formalism.MainStatements.RankOne
variable {k r : ℕ}
namespace Formalism.MainStatements.RankOne
theorem _root_.solution {x y C b : ℝ} (hx : 0 < x) (hy : 0 < y) (hC : 0 < C) (hb : 0 ≤ b) (h : y ≤ C * x) :
    x ^ (-b) ≤ C ^ b * y ^ (-b) := by
  rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le, ← Real.inv_rpow hx.le, ← Real.inv_rpow hy.le,
    ← Real.mul_rpow hC.le (inv_nonneg.mpr hy.le)]
  apply Real.rpow_le_rpow (inv_nonneg.mpr hx.le) _ hb
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hx hy]
  linarith
end Formalism.MainStatements.RankOne
