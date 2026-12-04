-- Prove2me | Theorems.hex_2e.hex_33.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_WeierstrassODE_diff_identity
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.WeierstrassODE.diff_identity
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:13:22.455609+00:00
-- url     : https://prove2.me/theorems/2e33d5cb-fde5-5699-a25c-a49a80f4c1d4
-- title:
--   Weierstrass ODE: diff identity
-- statement:
--   The Weierstrass ODE construction uses the diff identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/WeierstrassUniqueness/WeierstrassPEventuallyEq.lean#L47-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/WeierstrassUniqueness/WeierstrassPEventuallyEq.lean#L47-L59

import Definitions.hex_1f.hex_57.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ComplexMultiplication_UniqInvOfLat
import Definitions.hex_8f.hex_24.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_WeierstrassPEventuallyEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5 Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.WeierstrassODE
open Filter Topology

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.WeierstrassODE.diff_identity (L L' : PeriodPair) (h2 : L.g₂ = L'.g₂) (h3 : L.g₃ = L'.g₃) (z : ℂ)
    (hz0 : z ≠ 0) (hz : z ∉ L.lattice) (hz' : z ∉ L'.lattice) :
    z * (L.derivWeierstrassPExcept 0 z - L'.derivWeierstrassPExcept 0 z) *
        (z ^ 3 * (L.derivWeierstrassPExcept 0 z + L'.derivWeierstrassPExcept 0 z) - 4) =
      (L.weierstrassPExcept 0 z - L'.weierstrassPExcept 0 z) *
        (4 * ((1 + z ^ 2 * L.weierstrassPExcept 0 z) ^ 2
          + (1 + z ^ 2 * L.weierstrassPExcept 0 z) * (1 + z ^ 2 * L'.weierstrassPExcept 0 z)
          + (1 + z ^ 2 * L'.weierstrassPExcept 0 z) ^ 2) - L.g₂ * z ^ 4) := by sorry
