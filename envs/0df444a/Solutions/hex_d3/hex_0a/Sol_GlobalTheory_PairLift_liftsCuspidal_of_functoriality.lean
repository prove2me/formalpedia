-- Prove2me | solution 1 for GlobalTheory.PairLift.liftsCuspidal_of_functoriality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T10:18:50.822754+00:00
-- url     : https://prove2.me/submissions/2574f134-d882-47f0-93a5-c3396459b5f8

import Mathlib
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_52.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspAlongOfPairLifts
import Definitions.hex_ba.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRealDiscreteSeriesDataThetaPropertiesStatement
import Definitions.hex_c3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaPairAnalyticHypothesesOfDiscreteSeriesStatement
import Definitions.hex_1b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftsCuspidalOfFunctoriality
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_LocalQuadraticParts_ClosedAbsoluteShare_const
import Theorems.hex_3f.hex_ff.Thm_GlobalTheory_Chain_IoLift_FockOrbit_CoefCont_const
import Theorems.hex_47.hex_74.Thm_GlobalTheory_CoverModel_bridge
import Theorems.hex_f8.hex_ab.Thm_GlobalTheory_HasQExpansion_const
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_99.hex_68.Thm_GlobalTheory_Mem_PosDirichlet_const
import Theorems.hex_aa.hex_b2.Thm_GlobalTheory_OddRank_const
import Theorems.hex_e0.hex_4d.Thm_GlobalTheory_OnePlaceFock_laws
import Theorems.hex_36.hex_37.Thm_GlobalTheory_PairLift_liftsCuspidal
import Theorems.hex_e8.hex_d5.Thm_GlobalTheory_T_exists_real_discreteSeries_data_theta_properties
import Theorems.hex_d1.hex_e0.Thm_GlobalTheory_T_thetaPairAnalyticHypotheses_of_discreteSeries
import Theorems.hex_d0.hex_f9.Thm_GlobalTheory_UnitarySmVec_SmFam_const
import Theorems.hex_a2.hex_4e.Thm_GlobalTheory_VacuumCharacter_vacChar
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_a3.hex_a4.Thm_UpperTheory_MU_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PairLift
namespace GlobalTheory.PairLift
theorem _root_.solution (hD : GlobalTheory.Published.DiscreteSeriesCover) (hH : GlobalTheory.Published.HarishChandraModules)
    (hC : GlobalTheory.Published.CuspRapidDecay) (hW : GlobalTheory.Published.CasselmanWallach) : GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.LiftsCuspidal := by
  obtain ⟨X, hX, -, -, h3, h4, h5⟩ := GlobalTheory.T.exists_real_discreteSeries_data_theta_properties hD hH
  have I := fun D => GlobalTheory.T.thetaPairAnalyticHypotheses_of_discreteSeries hD hH hC hW D X hX
  exact liftsCuspidal X hX h3 h4 h5 hH hC (fun D => (I D).bridge) (fun D => (I D).vacChar) (fun D => (I D).lie)
    (fun D => (I D).cpt) (fun D => (I D).dense) (fun D => (I D).laws) (fun D => (I D).const) (fun D => (I D).ext)
end GlobalTheory.PairLift
