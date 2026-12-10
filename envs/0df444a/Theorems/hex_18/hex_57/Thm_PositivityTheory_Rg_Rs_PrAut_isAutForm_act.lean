-- Prove2me | Theorems.hex_18.hex_57.Thm_PositivityTheory_Rg_Rs_PrAut_isAutForm_act
-- name    : PositivityTheory.Rg.Rs.PrAut.isAutForm_act
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T05:47:18.556075+00:00
-- url     : https://prove2.me/theorems/18570e55-96a0-56d2-8a3d-d8ac4899c7bd
-- title:
--   Pr Aut: is Aut Form act
-- statement:
--   The Pr Aut construction uses the is Aut Form act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PPrAut.lean#L13-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PPrAut.lean#L13-L83

import Definitions.hex_c4.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_TwistedSlicesSquareIntegrable
import Definitions.hex_b0.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportSum
import Definitions.hex_9d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormDerivativeModerateGrowth
import Definitions.hex_38.hex_cf.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PPrAut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspStab
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.PrAut
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}

theorem PositivityTheory.Rg.Rs.PrAut.isAutForm_act (hF : GlobalTheory.Published.AutomorphicFormsFiniteGL) (o : Op E N) {φ : Sm E N} (h : IsAutForm φ) :
    IsAutForm (act o φ) := by sorry
