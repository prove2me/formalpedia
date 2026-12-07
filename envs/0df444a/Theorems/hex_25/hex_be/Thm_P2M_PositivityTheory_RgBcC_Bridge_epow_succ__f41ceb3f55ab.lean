-- Prove2me | Theorems.hex_25.hex_be.Thm_P2M_PositivityTheory_RgBcC_Bridge_epow_succ__f41ceb3f55ab
-- name    : P2M_PositivityTheory_RgBcC_Bridge_epow_succ__f41ceb3f55ab
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T23:12:11.296333+00:00
-- url     : https://prove2.me/theorems/25be5ea3-8051-50b7-baa7-216b9af7aa37
-- title:
--   P2 M Positivity Theory Rg Bc C Bridge epow succ  f41ceb3f55ab: P2 M Positivity Theory Rg Bc C Bridge epow succ  f41ceb3f55ab
-- statement:
--   The P2 M Positivity Theory Rg Bc C Bridge epow succ  f41ceb3f55ab construction uses the P2 M Positivity Theory Rg Bc C Bridge epow succ  f41ceb3f55ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/InfinitesimalCharacterGL/NatDegreeDefectGelf.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/InfinitesimalCharacterGL/NatDegreeDefectGelf.lean#L21-L24

import Definitions.hex_28.hex_c9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_EopW
import Definitions.hex_9f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CapelliOfGelfand
import Definitions.hex_40.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QminorPolyMap
import Definitions.hex_70.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QdetAddOneSubEqSumQminorStatement
import Definitions.hex_9d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TracedQminorComatrixTruncatedInverseStatement
import Definitions.hex_f1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QdetPolyMapMonicStatement
import Definitions.hex_ea.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceElementGelfandPolynomialFormula
import Definitions.hex_19.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_NatDegreeDefectGelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Polynomial Finset Formalism.REAL
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Bridge

theorem P2M_PositivityTheory_RgBcC_Bridge_epow_succ__f41ceb3f55ab {A : Type} [Ring A] {n : ℕ} (M : Fin n → Fin n → A) (k : ℕ) (i j : Fin n) :
    epow M (k + 1) i j = ∑ c, M i c * epow M k c j := by sorry

alias «PositivityTheory».«RgBcC».«Bridge».«epow_succ'» := P2M_PositivityTheory_RgBcC_Bridge_epow_succ__f41ceb3f55ab
