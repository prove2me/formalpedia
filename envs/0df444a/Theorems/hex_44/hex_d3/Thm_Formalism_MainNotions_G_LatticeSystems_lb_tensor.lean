-- Prove2me | Theorems.hex_44.hex_d3.Thm_Formalism_MainNotions_G_LatticeSystems_lb_tensor
-- name    : Formalism.MainNotions.G.LatticeSystems.lb_tensor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T06:10:57.608723+00:00
-- url     : https://prove2.me/theorems/44d39be5-6330-450b-96c5-4a833c14b9b9
-- title:
--   Lattice Systems: lb tensor
-- statement:
--   The Lattice Systems construction uses the lb tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1678-L1691
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1678-L1691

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

theorem Formalism.MainNotions.G.LatticeSystems.lb_tensor (O Kf : Type) [CommRing O] [Field Kf] [Algebra O Kf] {S : Type} [Fintype S] {k n : ℕ}
    (M M' : S → Submodule O (MvPolynomial (Fin k × Fin n) Kf)) (c : S → Kf)
    (h : ∀ s, ∀ F ∈ M s, c s • F ∈ M' s) :
    ∀ P ∈ tensorLat O Kf M, (∏ s, c s) • P ∈ tensorLat O Kf M' := by sorry
