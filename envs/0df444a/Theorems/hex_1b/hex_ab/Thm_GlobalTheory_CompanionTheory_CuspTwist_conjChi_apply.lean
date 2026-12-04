-- Prove2me | Theorems.hex_1b.hex_ab.Thm_GlobalTheory_CompanionTheory_CuspTwist_conjChi_apply
-- name    : GlobalTheory.CompanionTheory.CuspTwist.conjChi_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:30:03.751485+00:00
-- url     : https://prove2.me/theorems/1bab1422-e9dc-5e37-bcbb-3b8e229020a1
-- title:
--   Cusp Twist: conj Chi apply
-- statement:
--   The Cusp Twist construction uses the conj Chi apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteGeneralizedEigenspaceCofiniteDecomposition.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteGeneralizedEigenspaceCofiniteDecomposition.lean#L17-L19

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_CuspInvariantsFinite_CuspInvFin
import Definitions.hex_53.hex_bc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FiniteRankZero_3e3ee63b7f423cb8
import Definitions.hex_8a.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__NotIsTemperedGLDetRepTwo_09eadfe22f830d76
import Definitions.hex_ed.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteGeneralizedEigenspaceCofiniteDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl Formalism.L2.Host
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspTwist
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CompanionTheory.CuspTwist.conjChi_apply (χ : HChar E) (z : Module.End ℂ (Sm E a)) (φ : Sm E a) :
    conjChi a χ z (mulChi a χ φ) = mulChi a χ (z φ) := by sorry
