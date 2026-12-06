-- Prove2me | solution 2 for PositivityTheory.ThKG.Loc.Cone.Id.cp_loc_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:46:58.084999+00:00
-- url     : https://prove2.me/submissions/9020acd4-36bd-4a43-a185-d11c0144594d

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_3b.hex_71.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealA
import Theorems.hex_38.hex_19.Thm_PositivityTheory_ThKG_Loc_Cone_Id_cp_apply
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_24.hex_66.Thm_GlobalTheory_LFun_finSingle_ne
import Theorems.hex_1c.hex_1e.Thm_GlobalTheory_LFun_finTens_locIdele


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
variable (hσ : ∀ x, σ (σ x) = x)
namespace PositivityTheory.ThKG.Loc.Cone.Id
theorem _root_.solution {w u : HeightOneSpectrum (𝓞 E)} (h : u ≠ w) (y : (w.adicCompletion E)ˣ) :
    cp F u (locIdele F w y : AE F E) = 1 := by
  rw [cp_apply, finTens_locIdele]; exact finSingle_ne h _
end PositivityTheory.ThKG.Loc.Cone.Id
