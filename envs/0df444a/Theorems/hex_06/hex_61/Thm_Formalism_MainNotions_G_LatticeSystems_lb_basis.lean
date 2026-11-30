-- Prove2me | Theorems.hex_06.hex_61.Thm_Formalism_MainNotions_G_LatticeSystems_lb_basis
-- name    : Formalism.MainNotions.G.LatticeSystems.lb_basis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T06:10:13.168792+00:00
-- url     : https://prove2.me/theorems/06612fbe-f697-40d1-a25c-e1ecfa4398a3
-- title:
--   Lattice Systems: lb basis
-- statement:
--   The Lattice Systems construction uses the lb basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1572-L1589
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1572-L1589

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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial

theorem Formalism.MainNotions.G.LatticeSystems.lb_basis (R : Type) [CommRing R] [IsDomain R] (k n : ℕ) (ν : Fin n → ℕ) :
    ∃ b : ssIdx k n ν → MvPolynomial (Fin k × Fin n) R,
      IsWeightBasis R k n ν b (fun m => rowWt m.1) ∧
      ∀ (m : ssIdx k n ν) (r : ℕ),
        (∑ a : Fin k with a.val < r, rowWt m.1 a) ≤ ∑ t : Fin n with t.val < r, ν t := by sorry
