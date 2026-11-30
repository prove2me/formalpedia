-- Prove2me | Theorems.hex_3e.hex_c8.Thm_Formalism_MainNotions_G_LatticeSystems_lc_snf
-- name    : Formalism.MainNotions.G.LatticeSystems.lc_snf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:48:01.563625+00:00
-- url     : https://prove2.me/theorems/3ec80443-5704-5ffb-ad4b-a2cdc220d694
-- title:
--   Lattice Systems: lc snf
-- statement:
--   The Lattice Systems construction uses the lc snf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2036-L2096
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2036-L2096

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
open Formalism.MainNotions.G

theorem Formalism.MainNotions.G.LatticeSystems.lc_snf {W Qq : Type} [CommRing W] [IsDomain W] [IsPrincipalIdealRing W] [Field Qq] [Algebra W Qq]
    [IsFractionRing W Qq] (p n' r k : ℕ) (hp0 : (p : W) ≠ 0) (e : Edge W Qq k) (he : IsEdge p n' r e) :
    ∃ (b' : Fin k → (Fin k → Qq)) (a : Fin k → W),
      e.tgt = Submodule.span W (Set.range b') ∧
      e.src = Submodule.span W (Set.range fun i => a i • b' i) ∧
      (∀ i, a i ∣ (p : W)) ∧
      Nat.card (↥e.tgt ⧸ Submodule.comap e.tgt.subtype e.src) = ∏ i, Nat.card (W ⧸ Ideal.span {a i}) := by sorry
