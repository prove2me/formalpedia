-- Prove2me | Theorems.hex_08.hex_65.Thm_RootFieldNumerics_Pc_map_linA_pow
-- name    : RootFieldNumerics.Pc.map_linA_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:03:43.052822+00:00
-- url     : https://prove2.me/theorems/086559fa-2ede-40d5-b62d-6da7f06b425d
-- title:
--   Pc: map lin A pow
-- statement:
--   The Pc construction uses the map lin A pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/LinearRootPowerLipschitz.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/LinearRootPowerLipschitz.lean#L41-L47

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_2c.hex_19.Def_Development_WeilBound_CoreStatements_FlagImmersions_MapProdLinear
import Definitions.hex_9e.hex_8c.Def_Development_WeilBound_CoreStatements_FlagImmersions_LinearRootPowerLipschitz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open RootFieldNumerics RootFieldNumerics.Pc

theorem RootFieldNumerics.Pc.map_linA_pow {Ψ : Type} [Fintype Ψ] {N : ℕ} (d : ℕ) (Φ : RPA Ψ N →ₗ[ℝ] ℝ)
    (lam : Wt Ψ N) (s : ℝ) [Fintype (Fin d → Option (Ψ × Fin N))] :
    Φ (linA lam s ^ d) = ∑ w : Fin d → Option (Ψ × Fin N), (∏ k, linCoef lam s (w k)) *
      Φ (monomial (∑ k, Finsupp.single (w k) 1) 1) := by sorry
