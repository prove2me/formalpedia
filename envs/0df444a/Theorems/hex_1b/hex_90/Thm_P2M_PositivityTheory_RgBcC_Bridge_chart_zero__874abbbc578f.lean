-- Prove2me | Theorems.hex_1b.hex_90.Thm_P2M_PositivityTheory_RgBcC_Bridge_chart_zero__874abbbc578f
-- name    : P2M_PositivityTheory_RgBcC_Bridge_chart_zero__874abbbc578f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:24:25.582213+00:00
-- url     : https://prove2.me/theorems/1b90a410-d011-5ddc-9378-42864700eace
-- title:
--   P2 M Positivity Theory Rg Bc C Bridge chart zero  874abbbc578f: P2 M Positivity Theory Rg Bc C Bridge chart zero  874abbbc578f
-- statement:
--   The P2 M Positivity Theory Rg Bc C Bridge chart zero  874abbbc578f construction uses the P2 M Positivity Theory Rg Bc C Bridge chart zero  874abbbc578f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/InfinitesimalCharacterGL/PChart.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/InfinitesimalCharacterGL/PChart.lean#L24-L25

import Definitions.hex_19.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_NatDegreeDefectGelf
import Definitions.hex_d3.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirSignatureMemCenter
import Definitions.hex_79.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MapSingleAtEmb
import Mathlib
import Definitions.hex_a6.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterThetaInvariantExponent
import Definitions.hex_11.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_PChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep Polynomial Finset
open scoped ContDiff
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Bridge
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem P2M_PositivityTheory_RgBcC_Bridge_chart_zero__874abbbc578f (g : GA E a) (x : Lie E a) : chart (0 : GA E a → ℂ) g x = 0 := by sorry

alias «PositivityTheory».«RgBcC».«Bridge».«chart_zero'» := P2M_PositivityTheory_RgBcC_Bridge_chart_zero__874abbbc578f
