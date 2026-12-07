-- Prove2me | Theorems.hex_1a.hex_72.Thm_GlobalTheory_CompanionTheory_RSZeta_restrict_Dt_two_null
-- name    : GlobalTheory.CompanionTheory.RSZeta.restrict_Dt_two_null
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:21.016491+00:00
-- url     : https://prove2.me/theorems/1a725656-893d-5fdc-947a-e24a3c7eb69b
-- title:
--   RSZeta: restrict Dt two null
-- statement:
--   The RSZeta construction uses the restrict Dt two null property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundaryZetaTermFunctionalEquation.lean#L13-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundaryZetaTermFunctionalEquation.lean#L13-L33

import Mathlib
import Definitions.hex_83.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleCpowDetInverseTwist
import Definitions.hex_a9.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundaryZetaTermFunctionalEquation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSZeta

theorem GlobalTheory.CompanionTheory.RSZeta.restrict_Dt_two_null {μ : Measure G2} {𝓕 : Set G2} {mK : Measure KA} {𝓓 : Set Jd}
    (hG : Ad3.R.G1a) (h0 : Set0 μ 𝓕 mK 𝓓) : (μ.restrict 𝓕) {g | Dt g ∈ ({2} : Set ℝ)} = 0 := by sorry
