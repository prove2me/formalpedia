-- Prove2me | Theorems.hex_30.hex_49.Thm_Formalism_MainNotions_G_LatticeSystems_jd_lat
-- name    : Formalism.MainNotions.G.LatticeSystems.jd_lat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T06:10:49.372048+00:00
-- url     : https://prove2.me/theorems/3049d39a-5e4f-4740-b654-c29577201691
-- title:
--   Lattice Systems: jd lat
-- statement:
--   The Lattice Systems construction uses the jd lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2679-L2680
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2679-L2680

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 MvPolynomial
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf)
variable {P} (C : Level P)

theorem Formalism.MainNotions.G.LatticeSystems.jd_lat (γ : C.Γ) (L : P.Tup) (hL : P.IsLatTup L) : P.IsLatTup (C.smul γ L) := by sorry
