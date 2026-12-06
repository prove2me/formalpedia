-- Prove2me | Theorems.hex_20.hex_3f.Thm_GlobalTheory_ThK_Dbl_Herm_kInt_open
-- name    : GlobalTheory.ThK.Dbl.Herm.kInt_open
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:46:17.391495+00:00
-- url     : https://prove2.me/theorems/203f7bf8-8372-5bfb-a75c-16f49a676cc3
-- title:
--   Herm: k Int open
-- statement:
--   The Herm construction uses the k Int open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/HermCpt.lean#L164-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/HermCpt.lean#L164-L169

import Definitions.hex_1d.hex_d7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HermRank
import Definitions.hex_4b.hex_9d.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsMaximalCompactInfinite
import Definitions.hex_f8.hex_ca.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatArch
import Definitions.hex_0a.hex_20.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopology
import Definitions.hex_7e.hex_cf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HermCpt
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}

theorem GlobalTheory.ThK.Dbl.Herm.kInt_open (J : Matrix (Fin n) (Fin n) E) : IsOpen (kInt σ J : Set (UA σ J)) := by sorry
