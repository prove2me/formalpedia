-- Prove2me | solution 1 for PositivityTheory.ThKW.lat_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:35:48.205406+00:00
-- url     : https://prove2.me/submissions/7b0d5a9b-ddc0-448b-83d0-452381356d94

import Definitions.hex_dc.hex_d9.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_GoodLat
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
import Definitions.hex_a9.hex_3d.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatRepA
import Theorems.hex_93.hex_a2.Thm_PositivityTheory_ThKW_LatRepA_exists_dualBasis
import Theorems.hex_88.hex_c0.Thm_PositivityTheory_ThKW_LatRepA_tm_nsmul
import Theorems.hex_84.hex_b5.Thm_PositivityTheory_ThKW_LatRepA_eq_sum_coordM
import Theorems.hex_03.hex_8a.Thm_PositivityTheory_ThKW_LatRepA_tm_mem_latOF
import Theorems.hex_cd.hex_74.Thm_PositivityTheory_ThKW_LatRepA_fin_coord
import Theorems.hex_02.hex_f7.Thm_PositivityTheory_ThKW_LatRepA_pair_nsmul
import Theorems.hex_d8.hex_75.Thm_PositivityTheory_ThKW_LatRepA_nat_mul_mem
import Theorems.hex_3d.hex_2f.Thm_Formalism_L2_Col_Deco_Ok_exists_dualBasis
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF
open PositivityTheory PositivityTheory.ThKW
open LatRepA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {nS nT : ℕ} {Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)}
namespace PositivityTheory.ThKW
theorem _root_.solution (h : GoodLat Λ) (x : WOF F E nS nT) (hx : x.map (infPartF F E) = 0) :
    ∃ N : ℕ, 0 < N ∧ N • x ∈ latOF F E nS nT Λ := by
  obtain ⟨m, y, l, hy, _, e⟩ := exists_dualBasis (F := F) h
  choose N hN hN' using fun j => nat_mul_mem (coordM (AF F) (l j) x).2
  refine ⟨∏ j, N j, Finset.prod_pos fun j _ => hN j, ?_⟩
  rw [eq_sum_coordM e x, Finset.smul_sum]
  refine AddSubgroup.sum_mem _ fun j _ => ?_
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem N (Finset.mem_univ j)
  rw [fin_coord hx, tm_nsmul, pair_nsmul, hc, mul_comm, mul_smul]
  exact tm_mem_latOF (nsmul_mem (hN' j) c) (hy j)
end PositivityTheory.ThKW
