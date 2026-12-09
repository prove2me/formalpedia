-- Prove2me | solution 1 for GlobalTheory.LocM.exists_loc_extA_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T18:42:39.542084+00:00
-- url     : https://prove2.me/submissions/e42bdb00-01d4-40ce-a031-1970544adcca

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_32.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocExtANat
import Theorems.hex_50.hex_d6.Thm_Formalism_MainNotions_DIV_Inh_nonempty_coefficient_field


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open GlobalTheory GlobalTheory.LocM
namespace GlobalTheory.LocM
theorem _root_.solution :
    ∀ (D : D7) (N j p : ℕ), ∃ L : ModuliIntegralCharts.Loc D N j p, Nonempty (ModuliIntegralCharts.ExtA D L) :=
  fun D N j p =>
    ⟨Formalism.MainNotions.DIV.Inh.LocalProvisionModel.locM D N j p (Formalism.MainNotions.DIV.Inh.LocalProvisionModel.mpTrivialAb D p (Formalism.MainNotions.DIV.Inh.nonempty_coefficient_field p).some),
      ⟨Formalism.MainNotions.DIV.Inh.LocalProvisionModel.extM D N j p (Formalism.MainNotions.DIV.Inh.LocalProvisionModel.mpTrivialAb D p (Formalism.MainNotions.DIV.Inh.nonempty_coefficient_field p).some)⟩⟩
end GlobalTheory.LocM
