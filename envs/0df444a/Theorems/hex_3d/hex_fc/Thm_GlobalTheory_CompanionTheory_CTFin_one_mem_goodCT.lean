-- Prove2me | Theorems.hex_3d.hex_fc.Thm_GlobalTheory_CompanionTheory_CTFin_one_mem_goodCT
-- name    : GlobalTheory.CompanionTheory.CTFin.one_mem_goodCT
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:39:46.357143+00:00
-- url     : https://prove2.me/theorems/3dfcf089-2f78-4083-bd25-6bf66f0e3530
-- title:
--   CTFin: one mem good CT
-- statement:
--   The CTFin construction uses the one mem good CT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneMemGoodCT.lean#L79-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneMemGoodCT.lean#L79-L83

import Mathlib
import Definitions.hex_a8.hex_c7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_GenSpace
import Definitions.hex_4f.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_LeviEmbMemNormalizerLower
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}

theorem GlobalTheory.CompanionTheory.CTFin.one_mem_goodCT (L : Subgroup (GL (Fin (r + s)) (Af E))) :
    oneFn E (r + s) ∈ goodCT L (Representation.trivial ℂ (Kinf E (r + s)) ℂ) ∅ := by sorry
