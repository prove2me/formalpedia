-- Prove2me | solution 1 for RootFieldNumerics.Pc.linA_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:07:09.314459+00:00
-- url     : https://prove2.me/submissions/54cda4bc-6b37-4da7-b79a-788776a69a68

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
namespace RootFieldNumerics.Pc
theorem _root_.solution {Ψ : Type} [Fintype Ψ] {N : ℕ} (lam : Wt Ψ N) (s : ℝ) :
    linA lam s = ∑ j, C (linCoef lam s j) * X j := by
  rw [Fintype.sum_option]
  simp [linA, toA, linRoot, linCoef, add_comm]
end RootFieldNumerics.Pc
