-- Prove2me | solution 1 for GlobalTheory.RunIn.Check.l1At_add_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:22:27.913494+00:00
-- url     : https://prove2.me/submissions/79b3a44e-e054-4502-b950-841c52b4afc4

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_82.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongrOfDvdModulus
import Definitions.hex_78.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsHermCoordOfDatum
import Definitions.hex_c4.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonal
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsLawsCoreGamAt
import Theorems.hex_4d.hex_3e.Thm_GlobalTheory_RunIn_Check_l1At_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunIn GlobalTheory.RunIn.Check
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
variable {K : Type} [Field K] {ι : Type} (σ : K →+* ℂ)
namespace GlobalTheory.RunIn.Check
theorem _root_.solution (P Q : MvPolynomial ι K) : l1At σ (P + Q) ≤ l1At σ P + l1At σ Q := by
  classical
  rw [l1At_eq_sum σ (P + Q) (P.support ∪ Q.support) MvPolynomial.support_add,
    l1At_eq_sum σ P (P.support ∪ Q.support) Finset.subset_union_left,
    l1At_eq_sum σ Q (P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add, map_add]
  exact norm_add_le _ _
end GlobalTheory.RunIn.Check
