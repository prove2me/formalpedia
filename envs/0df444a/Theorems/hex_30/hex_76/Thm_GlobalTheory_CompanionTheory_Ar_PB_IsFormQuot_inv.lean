-- Prove2me | Theorems.hex_30.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsFormQuot_inv
-- name    : GlobalTheory.CompanionTheory.Ar.PB.IsFormQuot.inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:18:23.173815+00:00
-- url     : https://prove2.me/theorems/30763c17-8f1a-4173-8cb1-18fd94f9d102
-- title:
--   Is Form Quot: inv
-- statement:
--   The Is Form Quot construction uses the inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsBlockDiagMapGenBlock.lean#L92-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsBlockDiagMapGenBlock.lean#L92-L99

import Mathlib
import Definitions.hex_d3.hex_db.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GenericBlockMatrixIsBlockDiag
import Definitions.hex_c7.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CauchyBinet
import Definitions.hex_ee.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBlockDiagMapGenBlock
import Theorems.hex_80.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
variable {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}

theorem GlobalTheory.CompanionTheory.Ar.PB.IsFormQuot.inv {s : Φ} (hs : IsFormQuot y s) : IsFormQuot y s⁻¹ := by sorry
