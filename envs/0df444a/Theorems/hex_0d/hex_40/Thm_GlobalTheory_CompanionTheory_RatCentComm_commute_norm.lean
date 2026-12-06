-- Prove2me | Theorems.hex_0d.hex_40.Thm_GlobalTheory_CompanionTheory_RatCentComm_commute_norm
-- name    : GlobalTheory.CompanionTheory.RatCentComm.commute_norm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T22:25:06.356126+00:00
-- url     : https://prove2.me/theorems/0d404239-78ed-56cd-bf33-e42126681e68
-- title:
--   Rat Cent Comm: commute norm
-- statement:
--   The Rat Cent Comm construction uses the commute norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwCentRatFComm.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwCentRatFComm.lean#L13-L21

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_1a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedGLMassFormula
import Definitions.hex_3d.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentRatFComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RatCentComm

theorem GlobalTheory.CompanionTheory.RatCentComm.commute_norm {G : Type} [Group G] (θ : G →* G) (hθ : ∀ g, θ (θ g) = g) (D g : G)
    (hg : g ∈ twCent θ D) : g * (D * θ D) = (D * θ D) * g := by sorry
