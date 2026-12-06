-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.Id.lat_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:35:00.945068+00:00
-- url     : https://prove2.me/submissions/b0e193c9-21ef-4885-9d34-ff9f67774389

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_3b.hex_71.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealA
import Theorems.hex_ac.hex_48.Thm_PositivityTheory_ThKG_Loc_Cone_Id_cp_idem
import Theorems.hex_ed.hex_49.Thm_PositivityTheory_ThKG_Loc_Cone_Id_inAt_iff
import Theorems.hex_d3.hex_e7.Thm_PositivityTheory_ThKG_Loc_Cone_Id_inAt_of_lat
import Theorems.hex_e6.hex_68.Thm_PositivityTheory_ThKG_Loc_Cone_Id_lat_of_inAt
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Id
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes WithZero
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Idele
open Formalism.L2.Host (IsUnitAt IsUnifAt atFin unif unif_spec)
open FractionalIdeal (count)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem solution {𝔞 : FI E} (h0 : 𝔞 ≠ 0) {v : Pl F} {x : AE F E} : idem F v • x ∈ Lat 𝔞 v ↔ InAt 𝔞 v x := by
  exact ⟨fun h => inAt_iff.2 fun w hw => cp_idem hw x ▸ inAt_iff.1 (inAt_of_lat h0 h) w hw, lat_of_inAt h0⟩
