-- Prove2me | Theorems.hex_00.hex_2a.Thm_PositivityTheory_Sph_M2_modSt_of
-- name    : PositivityTheory.Sph.M2.modSt_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:16:36.093202+00:00
-- url     : https://prove2.me/theorems/002a305f-e6c1-52d9-84b3-5a3ce112514f
-- title:
--   M2: mod St of
-- statement:
--   The M2 construction uses the mod St of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/RelIndexTransport.lean#L28-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/RelIndexTransport.lean#L28-L91

import Definitions.hex_04.hex_e6.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ChartSt
import Definitions.hex_1a.hex_2e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalUnitScalingHaarProductFormula
import Definitions.hex_d2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OrdLEqNegLog
import Definitions.hex_d2.hex_5a.Def_Development_WeilBound_ThetaLifts_SphericalLattices_RelIndexTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  PositivityTheory.ThK PositivityTheory.ThKH.Iwas MeasureTheory GlobalTheory.Doubling

theorem PositivityTheory.Sph.M2.modSt_of (hC : ChartSt) (hL : LocModSt) : PositivityTheory.Sph.ModSt := by sorry
