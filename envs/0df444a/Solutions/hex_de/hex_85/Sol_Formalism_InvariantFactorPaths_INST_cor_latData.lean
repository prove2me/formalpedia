-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.INST.cor_latData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:30:58.735486+00:00
-- url     : https://prove2.me/submissions/5bd013ec-3a31-4e5d-be34-265194f40a4b

import Definitions.hex_05.hex_55.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SpreadSquare
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_5d.hex_eb.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LHwrowLemmas
import Definitions.hex_c9.hex_95.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_SwappedHighestWeightNeZero
import Theorems.hex_60.hex_4b.Thm_Formalism_InvariantFactorPaths_INST_cor_W_le_pol
import Theorems.hex_42.hex_47.Thm_Formalism_InvariantFactorPaths_INST_cor_stable
import Theorems.hex_dd.hex_bc.Thm_Formalism_InvariantFactorPaths_INST_cor_bound
import Theorems.hex_e3.hex_2e.Thm_Formalism_InvariantFactorPaths_PW_Top_latBasisPol
import Theorems.hex_ee.hex_03.Thm_Formalism_InvariantFactorPaths_PW_polLatData_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.INST
open Formalism.GradedWeylDivisibility Formalism.GM.M Formalism.GM.DimensionMonotonicity Formalism.InvariantFactorPaths.PW
variable {p : ℕ} [Fact p.Prime] {r n : ℕ}
namespace Formalism.InvariantFactorPaths.INST
theorem _root_.solution (h1 : RowGlOne) (hw : SwpWt) (hP : SwpPol) (ν : Fin n → ℕ) (l : ℕ)
    (hS : Spread ℚ_[p] r n ν l) :
    LatData p (GR p r ν) (swappedDualWeyl p r n ν) (IntPol p (Fin n × Fin r)).toAddSubgroup l := by
  have D := polLatData_of Formalism.InvariantFactorPaths.PW.Top.latBasisPol (p := p) (r := r) (vecL ν) (vecL ν) n
    (OrderIso.refl (Fin r)).toOrderEmbedding
  exact
    { stable := cor_stable h1 ν
      fd := by
        have := D.fd
        exact Submodule.finiteDimensional_of_le (cor_W_le_pol hP ν)
      finW := by
        obtain ⟨S, hS'⟩ := D.finW
        exact ⟨S, fun x hx => hS' x (cor_W_le_pol hP ν hx)⟩
      bound := cor_bound hw ν l hS
      closed := D.closed
      div := D.div
      graded := D.graded
      basis := fun U hU => D.basis U (hU.trans (cor_W_le_pol hP ν)) }
end Formalism.InvariantFactorPaths.INST
