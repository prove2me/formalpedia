-- Prove2me | solution 1 for P2M_GlobalTheory_ThK_Dbl_Herm_map_star_mul__a56d05dad567
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:47:23.630859+00:00
-- url     : https://prove2.me/submissions/bef49744-7bd4-4a35-abf7-be062aad5685

import Definitions.hex_1d.hex_d7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HermRank
import Definitions.hex_4b.hex_9d.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsMaximalCompactInfinite
import Definitions.hex_f8.hex_ca.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatArch
import Definitions.hex_0a.hex_20.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopology
import Definitions.hex_7e.hex_cf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HermCpt
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_40.hex_21.Thm_PositivityTheory_ThK_isCompact_of_units
import Theorems.hex_94.hex_b2.Thm_PositivityTheory_ThK_kc_closedU
import Theorems.hex_da.hex_a6.Thm_PositivityTheory_ThK_kc_cont_mat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.CompanionTheory.CMAdele Dense PositivityTheory.ThKF
open PositivityTheory.ThK (kc_ring adele_t2Space kc_smul kc_closedU kc_cont_mat isCompact_of_units)
open GlobalTheory.CompanionTheory.SW.Core (Oh)
attribute [local instance] kc_ring adele_t2Space kc_smul
open GlobalTheory.ThK.Dbl.Herm
namespace GlobalTheory.ThK.Dbl.Herm
theorem _root_.solution {a b c : Type} [Fintype b] (x : Matrix a b ℂ) (y : Matrix b c ℂ) :
    (x * y).map star = x.map star * y.map star := Matrix.map_mul (f := starRingEnd ℂ)
end GlobalTheory.ThK.Dbl.Herm
