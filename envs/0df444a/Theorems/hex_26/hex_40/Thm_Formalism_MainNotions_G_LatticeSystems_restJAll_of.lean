-- Prove2me | Theorems.hex_26.hex_40.Thm_Formalism_MainNotions_G_LatticeSystems_restJAll_of
-- name    : Formalism.MainNotions.G.LatticeSystems.restJAll_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:47:35.049269+00:00
-- url     : https://prove2.me/theorems/2640dad0-e27c-5f26-ba63-1838401f8fb8
-- title:
--   Lattice Systems: rest JAll of
-- statement:
--   The Lattice Systems construction uses the rest JAll of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L4390-L4400
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L4390-L4400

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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.restJAll_of (G : GAtP p) (hE : JEquiv G) (hD : G.TrivStab → G.FinClasses → JDelta G)
    (hR : Fin G.P.nV → G.FinClasses → JDelta G → JRank G)
    (hL : ∀ (t : Fin G.P.nV → ℕ) (B : Finset (Fin G.P.nV)) (Dd cStar : ℕ) (κ : Fin G.P.nV → ℝ), B.Nonempty →
      JDelta G → G.TrivStab →
      (∀ v ∈ B, LPprime (W := G.P.W v) (Qq := G.P.Qq v) (O := G.O) (Kf := G.Kf) p (G.P.n' v) (G.P.ι v) (G.P.σ v)
        G.P.w G.P.r (G.P.lam0 v) (t v) Dd (κ v) cStar) → JLocal G t B Dd κ) : RestJAll G := by sorry
