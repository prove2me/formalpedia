-- Prove2me | Theorems.hex_3e.hex_1b.Thm_GlobalTheory_CompanionTheory_HomTrace_trace_sandwich
-- name    : GlobalTheory.CompanionTheory.HomTrace.trace_sandwich
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:22:59.549957+00:00
-- url     : https://prove2.me/theorems/3e1bfdb1-f736-436c-aa56-1a0c04df0585
-- title:
--   Hom Trace: trace sandwich
-- statement:
--   The Hom Trace construction uses the trace sandwich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimensionalOfHom.lean#L42-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimensionalOfHom.lean#L42-L61

import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_dc.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalOfHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HomTrace

theorem GlobalTheory.CompanionTheory.HomTrace.trace_sandwich {W H : Type} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ W] [FiniteDimensional ℂ H]
    (a : H →ₗ[ℂ] H) (b : W →ₗ[ℂ] W) :
    LinearMap.trace ℂ (W →ₗ[ℂ] H) (sandwich a b) =
      LinearMap.trace ℂ W b * LinearMap.trace ℂ H a := by sorry
