-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.T_le_lA_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:55:19.442981+00:00
-- url     : https://prove2.me/submissions/80df6995-1535-4b4e-8d30-e3f775a125e9

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_d8.hex_cf.Thm_P2M_Formalism_MainNotions_BesselShellMomentBounds_Hpk_sq__5476409281d1
import Theorems.hex_aa.hex_1a.Thm_Formalism_MainNotions_BesselShellMomentBounds_thetaH_isTheta
import Theorems.hex_4c.hex_b9.Thm_Formalism_MainNotions_BesselShellMomentBounds_form_eq_herm
import Theorems.hex_62.hex_fa.Thm_Formalism_MainNotions_BesselShellMomentBounds_len_le_lA
import Theorems.hex_ff.hex_63.Thm_Formalism_MainNotions_BesselShellMomentBounds_herm_fvec
import Theorems.hex_78.hex_ed.Thm_Formalism_HermitianLatticeCounting_Final_ExpansionTerms_majorant_lower_bound
import Theorems.hex_4f.hex_57.Thm_Formalism_QuantumDeterminants_ggHerm_unitary
import Theorems.hex_8d.hex_22.Thm_Formalism_QuantumDeterminants_unitary_group_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.S.Pv.Frames
variable {k r : ℕ}
local notation "NN" => 2 * r + k + 1
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z)
    (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (hg : g ∈ UH (Hpk k r)) :
    Tz k r z ≤ lA k r z g (Fin.last r) ^ 2 := by
  have hdet : IsUnit (Hpk k r).det := by
    have := congrArg Matrix.det (Hpk_sq' k r)
    rw [det_mul, det_one] at this
    exact IsUnit.of_mul_eq_one _ this
  have hginv : g⁻¹ ∈ UH (Hpk k r) := ((unitary_group_holds _ (Hpk k r) hdet).2.2 g hg).2
  have hcore := Formalism.HermitianLatticeCounting.Final.ExpansionTerms.majorant_lower_bound (EuclideanSpace ℂ (Fin (2 * r + k + 1))) (thetaH k r)
    (thetaH_isTheta k r) r (yv k r z g) (Tz k r z) (by
      intro a b
      rw [yv, yv, form_eq_herm, ggHerm_unitary _ _ hginv, herm_fvec z hz])
  refine le_trans hcore ?_
  have h0 : 0 ≤ Formalism.HermitianLatticeCounting.ExpansionTerms.majorantDistance (yv k r z g) (Fin.last r) := Metric.infDist_nonneg
  exact pow_le_pow_left₀ h0 (len_le_lA z g _) 2
end Formalism.MainNotions.BesselShellMomentBounds
