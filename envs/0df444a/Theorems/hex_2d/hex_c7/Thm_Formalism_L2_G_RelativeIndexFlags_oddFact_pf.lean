-- Prove2me | Theorems.hex_2d.hex_c7.Thm_Formalism_L2_G_RelativeIndexFlags_oddFact_pf
-- name    : Formalism.L2.G.RelativeIndexFlags.oddFact_pf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:52:56.500968+00:00
-- url     : https://prove2.me/theorems/2dc7549c-88ef-5c39-8c65-3e96a01c0aa1
-- title:
--   Relative Index Flags: odd Fact pf
-- statement:
--   The Relative Index Flags construction uses the odd Fact pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/WeylLatticeDescentHolds.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/WeylLatticeDescentHolds.lean#L8-L9

import Definitions.hex_bf.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescentOfIntegralModels
import Definitions.hex_f5.hex_8e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OddDualWeyl
import Definitions.hex_8b.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescentHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.L2.G.Cmp

theorem Formalism.L2.G.RelativeIndexFlags.oddFact_pf {K : Type} [Field K] (O : Type) [CommRing O] [Algebra O K] (m : ℕ) (lam : Fin (m + 1) → ℤ) :
    OddFact (K := K) O m lam := by sorry
