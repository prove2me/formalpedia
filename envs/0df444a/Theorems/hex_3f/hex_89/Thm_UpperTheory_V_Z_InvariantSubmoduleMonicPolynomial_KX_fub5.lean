-- Prove2me | Theorems.hex_3f.hex_89.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_KX_fub5
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX.fub5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:29:37.518442+00:00
-- url     : https://prove2.me/theorems/3f89033a-81d8-4f63-9e44-43dbea489d34
-- title:
--   KX: fub5
-- statement:
--   The KX construction uses the fub5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/HeightTwoBlocks/ZeroLine.lean#L81-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/HeightTwoBlocks/ZeroLine.lean#L81-L94

import Mathlib
import Definitions.hex_1c.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_HeightTwoBlocks_ZeroLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX.fub5 {A B T K N : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace T] [MeasurableSpace K] [MeasurableSpace N]
    (a : Measure A) (b : Measure B) (c : Measure T) (d : Measure K) (e : Measure N) [SFinite a] [SFinite b] [SFinite c] [SFinite d]
    [SFinite e] (Ψ : A × B × T × K × N → ℂ) (h : Integrable Ψ (a.prod (b.prod (c.prod (d.prod e))))) :
    ∫ p, Ψ p ∂a.prod (b.prod (c.prod (d.prod e))) = ∫ t, ∫ k, ∫ m : A × B, ∫ x, Ψ (m.1, m.2, t, k, x) ∂e ∂a.prod b ∂d ∂c := by sorry
