-- Prove2me | Theorems.hex_3b.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_FirstMin_continuous_sInf_sqrt_form
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.FirstMin.continuous_sInf_sqrt_form
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:42:56.029716+00:00
-- url     : https://prove2.me/theorems/3bfe622c-ae2d-59db-9f32-12c62eda59c9
-- title:
--   First Min: continuous s Inf sqrt form
-- statement:
--   The First Min construction uses the continuous s Inf sqrt form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ContinuousFirstMinimumFamily.lean#L56-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ContinuousFirstMinimumFamily.lean#L56-L100

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_5b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContinuousFirstMinimumFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.FirstMin

theorem GlobalTheory.CompanionTheory.Ar.Cusp.FirstMin.continuous_sInf_sqrt_form {X ι S : Type} [TopologicalSpace X] [Fintype ι]
    (Q : X → (ι → ℝ) → ℝ) (hQ : Continuous fun p : X × (ι → ℝ) => Q p.1 p.2)
    (hhom : ∀ x (r : ℝ) a, Q x (r • a) = r ^ 2 * Q x a)
    (hpos : ∀ x a, a ≠ 0 → 0 < Q x a) (c : S → ι → ℝ) (hc : ∀ s, c s ≠ 0) :
    Continuous fun x => sInf (Set.range fun s => Real.sqrt (Q x (c s))) := by sorry
