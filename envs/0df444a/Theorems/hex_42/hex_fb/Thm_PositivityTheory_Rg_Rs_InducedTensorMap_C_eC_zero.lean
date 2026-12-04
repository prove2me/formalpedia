-- Prove2me | Theorems.hex_42.hex_fb.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_C_eC_zero
-- name    : PositivityTheory.Rg.Rs.InducedTensorMap.C.eC_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:33:41.450471+00:00
-- url     : https://prove2.me/theorems/42fbe493-bd76-5c6d-bcbd-71f50ef827bb
-- title:
--   C: e C zero
-- statement:
--   The C construction uses the e C zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PIndMapC.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PIndMapC.lean#L20-L21

import Definitions.hex_06.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMapB
import Definitions.hex_7a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IwasawaDecompositionSmoothNearOne
import Definitions.hex_76.hex_4f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMapC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.Rs.InducedTensorMap.C
variable {E : Type} [Field E] [NumberField E] {r s : ℕ}

theorem PositivityTheory.Rg.Rs.InducedTensorMap.C.eC_zero (i : Fin r) : eC r s ⟨0, i⟩ = Fin.castAdd s i := by sorry
