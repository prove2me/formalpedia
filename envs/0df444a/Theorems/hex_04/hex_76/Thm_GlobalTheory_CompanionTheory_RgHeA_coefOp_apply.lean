-- Prove2me | Theorems.hex_04.hex_76.Thm_GlobalTheory_CompanionTheory_RgHeA_coefOp_apply
-- name    : GlobalTheory.CompanionTheory.RgHeA.coefOp_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:55:13.499432+00:00
-- url     : https://prove2.me/theorems/04765ab8-6876-53f9-8867-7178b404dfbe
-- title:
--   Rg He A: coef Op apply
-- statement:
--   The Rg He A construction uses the coef Op apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableMulInner.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableMulInner.lean#L49-L50

import Mathlib
import Definitions.hex_7d.hex_83.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_EigA
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_CoreStatements_BranchingTraces_ContinuousEmb
import Definitions.hex_64.hex_48.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_UnitaryMatrixCoefficientDecay
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint
import Definitions.hex_ee.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulInner
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgHeA
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem GlobalTheory.CompanionTheory.RgHeA.coefOp_apply (ν : Measure Γ) (τ : Γ → (H →L[ℂ] H)) (hτ : IsU τ) (f : Γ → ℂ) (hf : Integrable f ν) (b : H) :
    coefOp ν τ hτ f hf b = ∫ g, f g • τ g b ∂ν := by sorry
