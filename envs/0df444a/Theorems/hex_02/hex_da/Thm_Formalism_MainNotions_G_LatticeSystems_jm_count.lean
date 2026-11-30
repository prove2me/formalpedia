-- Prove2me | Theorems.hex_02.hex_da.Thm_Formalism_MainNotions_G_LatticeSystems_jm_count
-- name    : Formalism.MainNotions.G.LatticeSystems.jm_count
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:48:11.076587+00:00
-- url     : https://prove2.me/theorems/02da96e2-093e-5a16-991b-28035f4fde24
-- title:
--   Lattice Systems: jm count
-- statement:
--   The Lattice Systems construction uses the jm count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3467-L3546
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3467-L3546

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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.GradedWeylDivisibility

theorem Formalism.MainNotions.G.LatticeSystems.jm_count {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {n nS : ℕ} (q : O) (hq : q ≠ 0)
    (a : Fin nS → O) (cc : Fin n → Fin nS → O) (X : Fin nS → Fin n → O)
    (h : ∀ j k, ∑ i, cc j i * a i * X i k = if j = k then q else 0) :
    n ≤ Nat.card {i : Fin nS // a i ∣ q} := by sorry
