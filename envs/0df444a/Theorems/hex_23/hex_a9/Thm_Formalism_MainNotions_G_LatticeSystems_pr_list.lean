-- Prove2me | Theorems.hex_23.hex_a9.Thm_Formalism_MainNotions_G_LatticeSystems_pr_list
-- name    : Formalism.MainNotions.G.LatticeSystems.pr_list
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:47:24.504331+00:00
-- url     : https://prove2.me/theorems/23a93b16-81ee-5efd-a76a-71926262beae
-- title:
--   Lattice Systems: pr list
-- statement:
--   The Lattice Systems construction uses the pr list property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L77-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L77-L94

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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
variable (G : GAtP p) (y : Fin G.P.nV → Module.End G.O G.Fn) (hy : ∀ v F, y v F = G.yv v F)
include hy

theorem Formalism.MainNotions.G.LatticeSystems.pr_list {V : ℕ} (e : Fin V → Fin G.P.nV) (m : ℕ) (Sv : Fin G.P.nV → ℕ) (π : G.O) (c : ℕ)
    (hπ : π ^ c = (p : G.O)) (ε : Fin V → Bool) (l : List (Fin V)) (x : G.Fn) :
    ((l.map fun i => if ε i then y (e i) ^ m else (π ^ (c * Sv (e i))) • (1 : Module.End G.O G.Fn)).prod) x =
      ((p : G.O) ^ ((l.filter fun i => !ε i).map fun i => Sv (e i)).sum) •
        (((l.filter fun i => ε i).map e).foldr (fun v f => (G.yv v)^[m] ∘ f) id) x := by sorry
