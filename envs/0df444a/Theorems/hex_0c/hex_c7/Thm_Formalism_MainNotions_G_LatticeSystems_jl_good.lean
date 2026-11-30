-- Prove2me | Theorems.hex_0c.hex_c7.Thm_Formalism_MainNotions_G_LatticeSystems_jl_good
-- name    : Formalism.MainNotions.G.LatticeSystems.jl_good
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:48:27.493667+00:00
-- url     : https://prove2.me/theorems/0cc7c73c-72c9-5f52-aedd-fc8d2329a304
-- title:
--   Lattice Systems: jl good
-- statement:
--   The Lattice Systems construction uses the jl good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3875-L3930
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3875-L3930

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
open Pointwise
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.jl_good (G : GAtP p) (t : Fin G.P.nV → ℕ) (B : Finset (Fin G.P.nV)) (Dd cStar : ℕ)
    (hc : 4 * (Dd + 1) ≤ cStar) (hD : JDelta G) (hS1 : JStep1 G t B (Dd + 1)) (v : Fin G.P.nV) (hv : v ∈ B)
    (i : G.comp) (L : G.P.Tup) (hL : G.P.IsLatTup L) (K : ℕ) (src : Fin K → Lat G v) (F : Fin K → Pol G v)
    (h1 : ∀ k, IsEdge p (G.P.n' v) G.P.r ⟨src k, L v⟩)
    (h2 : ∀ k, F k ∈ piLattice₂ G v (t v) Slot.ball (src k))
    (h3 : ∀ k (L' : Lat G v), IsEdge p (G.P.n' v) G.P.r ⟨src k, L'⟩ → L' ≠ L v →
      ((p : G.Kf) ^ G.P.ArV v) • F k ∈ sc G (G.P.w ^ cStar) (piLattice₂ G v (t v) Slot.dual L'))
    (f : ∀ u, Pol G u) (hf : ∀ u, u ≠ v → f u ∈ piLattice₂ G u (t u) (vertexLabel B u) (L u))
    (z : Pol G v) (hz : z ∈ Submodule.span G.O (Set.range fun k => ((p : G.Kf) ^ G.P.ArV v) • F k)) :
    delta G i L (G.P.vEmb v z * ∏ u ∈ Finset.univ \ {v}, G.P.vEmb u (f u)) ∈
      JBof G t B ⊔ sc G ((p : G.O) ^ (Dd + 1)) (MBof G t B) := by sorry
