-- Prove2me | solution 1 for PositivityTheory.ThKW.LatRepA.fin_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:58:40.423385+00:00
-- url     : https://prove2.me/submissions/de9888aa-4c2b-4f7f-b7bd-2fef0b5677e7

import Definitions.hex_dc.hex_d9.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_GoodLat
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
import Definitions.hex_a9.hex_3d.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatRepA
import Theorems.hex_18.hex_7a.Thm_PositivityTheory_ThKW_LatRepA_coordM_zero
import Theorems.hex_fe.hex_06.Thm_PositivityTheory_ThKW_LatRepA_map_coordM
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open PositivityTheory.ThKW.LatRepA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {nS nT : ℕ}
set_option linter.unusedSectionVars false
namespace PositivityTheory.ThKW.LatRepA
theorem _root_.solution {l : Matrix (Fin nT) (Fin nS) E →ₗ[F] F} {u : WOF F E nS nT} (hu : u.map (infPartF F E) = 0) :
    coordM (AF F) l u = pairA F 0 (coordM (AF F) l u).2 := by
  have h := map_coordM (fstA F) l u
  have h' : u.map (Algebra.TensorProduct.map (fstA F) (AlgHom.id F E)) = 0 := hu
  rw [h', coordM_zero] at h
  exact Prod.ext h rfl
end PositivityTheory.ThKW.LatRepA
