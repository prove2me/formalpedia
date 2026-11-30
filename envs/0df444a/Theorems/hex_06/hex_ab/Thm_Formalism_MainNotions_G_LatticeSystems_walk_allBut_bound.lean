-- Prove2me | Theorems.hex_06.hex_ab.Thm_Formalism_MainNotions_G_LatticeSystems_walk_allBut_bound
-- name    : Formalism.MainNotions.G.LatticeSystems.walk_allBut_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:48:00.150139+00:00
-- url     : https://prove2.me/theorems/06ab77cb-5def-557c-9c2c-f2a7c3db1603
-- title:
--   Lattice Systems: walk all But bound
-- statement:
--   The Lattice Systems construction uses the walk all But bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L217-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L217-L312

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

theorem Formalism.MainNotions.G.LatticeSystems.walk_allBut_bound (G : GAtP p) (y : Fin G.P.nV → Module.End G.O G.Fn) (hy : ∀ v F, y v F = G.yv v F)
    (hcomm : ∀ (u v : Fin G.P.nV) (F : G.Fn), G.yv u (G.yv v F) = G.yv v (G.yv u F))
    {V : ℕ} (e : Fin V ↪ Fin G.P.nV) (t Sv : Fin G.P.nV → ℕ) (Dd S m : ℕ) (κ : Fin G.P.nV → ℝ)
    (hw : G.P.w ^ 2 = (p : G.O)) (hm : 1 ≤ m) (hS : ∀ v ∈ Finset.univ.map e, Sv v ≤ S)
    (hR : RestWalk G (Finset.univ.map e) t Dd κ) (β : ℕ) :
    AllButLE (p : G.O) G.Mna (prodIdeal G (Finset.univ.map e) m Sv G.Mna)
      ⌊(G.dna : ℝ) * (m : ℝ) ^ (β + 1) * esymmOn (Finset.univ.map e) κ (β + 1)⌋₊
      (tau (Finset.univ.map e) m Dd t + β * S) := by sorry
