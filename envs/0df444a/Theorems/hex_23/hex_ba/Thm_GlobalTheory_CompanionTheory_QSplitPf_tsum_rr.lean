-- Prove2me | Theorems.hex_23.hex_ba.Thm_GlobalTheory_CompanionTheory_QSplitPf_tsum_rr
-- name    : GlobalTheory.CompanionTheory.QSplitPf.tsum_rr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:37:44.527833+00:00
-- url     : https://prove2.me/theorems/23ba16a1-0ffe-5a70-8c6b-e9b02c0dbc2e
-- title:
--   QSplit Pf: tsum rr
-- statement:
--   The QSplit Pf construction uses the tsum rr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLocallyConstantOfRightInv.lean#L153-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLocallyConstantOfRightInv.lean#L153-L209

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantOfRightInv
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.BCT PositivityTheory.Rg.BcB.G8
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QSplitPf
variable {B : Type} [Group B]

theorem GlobalTheory.CompanionTheory.QSplitPf.tsum_rr (Γ' K : Subgroup B)
    (hfin : ∀ x : B, Finite (Γ' ⊓ K.map (MulAut.conj x).toMonoidHom : Subgroup B)) (y : B) :
    ∑' γ : Γ', rr Γ' K ((γ : B) * y) = 1 := by sorry
