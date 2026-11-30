-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_PhiISemipositive_proof_eafe8c83a2aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:37:18.425748+00:00
-- url     : https://prove2.me/submissions/f22bd51a-10e7-422a-970c-b500d0ec1b6a

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_8d.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightsNormal
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_cc.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PhiISemipositive
import Theorems.hex_3c.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_isPsh_two_mul_sub_log_nz_edaaa3b5c128

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree Metric
open ReciprocityTheory.AnForm.A (IsPsh)
open scoped Matrix ComplexOrder
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace PhiISemipositive
theorem _root_.solution : PhiISemipositive.Statement := by
  intro II Ψ _ K _ ι _ Ω _ _ E _ _ Em _ _ _ D I _ _ _ hI d U g hU _ _ hH
  exact D.herm.isPsh_two_mul_sub_log_nz _ hU _ I _ hI hH
end PhiISemipositive
end GroundTheory.Heights₂.Heights.NineStatements
