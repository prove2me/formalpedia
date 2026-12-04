-- Prove2me | Theorems.hex_2b.hex_85.Thm_GlobalTheory_CompanionTheory_CuspTwist_conjChi_cap
-- name    : GlobalTheory.CompanionTheory.CuspTwist.conjChi_cap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:23:42.804547+00:00
-- url     : https://prove2.me/theorems/2b856256-4a39-5b8a-b009-48e625df0d33
-- title:
--   Cusp Twist: conj Chi cap
-- statement:
--   The Cusp Twist construction uses the conj Chi cap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteGeneralizedEigenspaceCofiniteDecomposition.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteGeneralizedEigenspaceCofiniteDecomposition.lean#L21-L25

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

theorem GlobalTheory.CompanionTheory.CuspTwist.conjChi_cap (χ : HChar E) (τ : E →+* ℂ) (u : ℂ) :
    conjChi a χ (cap τ (u + expo χ τ)) = cap τ u := by sorry
