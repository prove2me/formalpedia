-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.LinkThIndep_of_IopIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:15:35.680742+00:00
-- url     : https://prove2.me/submissions/b0f1f0eb-8824-4eeb-9436-c97906317c6a

import Mathlib
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Theorems.hex_ec.hex_e6.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_relative_determinant_norm_one
import Theorems.hex_30.hex_d8.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_indep_of_det_norm_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem _root_.solution
    (hI : ∀ D : D7, ∀ cc : Ideal (𝓞 D.host.K), IsCurveIdeal D cc → ∀ δ : ℂ, IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
      IopIso D (tor0 D cc δ)) :
    LinkThIndep :=
  theta_norm_indep_of_det_norm_one hI relative_determinant_norm_one
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
