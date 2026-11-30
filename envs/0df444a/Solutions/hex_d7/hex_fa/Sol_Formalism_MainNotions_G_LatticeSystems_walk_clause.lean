-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.walk_clause
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:13:26.810041+00:00
-- url     : https://prove2.me/submissions/beb35b19-897c-44a2-9ce2-1a4db46eccd9

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_06.hex_ab.Thm_Formalism_MainNotions_G_LatticeSystems_walk_allBut_bound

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
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (y : Fin G.P.nV → Module.End G.O G.Fn) (hy : ∀ v F, y v F = G.yv v F)
    (hcomm : ∀ (u v : Fin G.P.nV) (F : G.Fn), G.yv u (G.yv v F) = G.yv v (G.yv u F))
    (VV : Finset (Fin G.P.nV)) (t Sv : Fin G.P.nV → ℕ) (Dd S m : ℕ) (κ : Fin G.P.nV → ℝ)
    (hw : G.P.w ^ 2 = (p : G.O)) (hm : 1 ≤ m) (hS : ∀ v ∈ VV, Sv v ≤ S)
    (hR : RestWalk G VV t Dd κ) (β : ℕ) :
    AllButLE (p : G.O) G.Mna (prodIdeal G VV m Sv G.Mna)
      ⌊(G.dna : ℝ) * (m : ℝ) ^ (β + 1) * esymmOn VV κ (β + 1)⌋₊ (tau VV m Dd t + β * S) := by
  have hVV : Finset.univ.map (VV.orderEmbOfFin rfl).toEmbedding = VV := Finset.map_orderEmbOfFin_univ VV rfl
  have := walk_allBut_bound G y hy hcomm (VV.orderEmbOfFin rfl).toEmbedding t Sv Dd S m κ hw hm
    (by rw [hVV]; exact hS) (by rw [hVV]; exact hR) β
  rw [hVV] at this
  exact this
end Formalism.MainNotions.G.LatticeSystems
