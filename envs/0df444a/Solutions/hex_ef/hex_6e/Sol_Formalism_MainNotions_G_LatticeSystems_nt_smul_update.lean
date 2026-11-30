-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.nt_smul_update
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:45:13.985645+00:00
-- url     : https://prove2.me/submissions/dbd482d9-5415-4b5a-9f1d-a1639fc1fddd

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
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (i : G.comp) (γ : (G.lev i).Γ) (v : Fin G.P.nV) (L : G.P.Tup)
    (A : Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v)) :
    (G.lev i).smul γ
      (Function.update (β := fun v => Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v)) L v A) =
    Function.update (β := fun v => Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v)) ((G.lev i).smul γ L) v
      (A.map (nt_phi (G.P.W v) ((G.lev i).act v γ))) := by
  funext u
  by_cases huv : u = v
  · subst huv
    have e1 : Function.update (β := fun v => Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v)) L u A u = A :=
      Function.update_self u A L
    have e2 : Function.update (β := fun v => Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v))
        ((G.lev i).smul γ L) u (A.map (nt_phi (G.P.W u) ((G.lev i).act u γ))) u =
        A.map (nt_phi (G.P.W u) ((G.lev i).act u γ)) := Function.update_self u _ _
    exact (congrArg (fun Z => Submodule.map (nt_phi (G.P.W u) ((G.lev i).act u γ)) Z) e1).trans e2.symm
  · have e1 : Function.update (β := fun v => Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v)) L v A u = L u :=
      Function.update_of_ne huv A L
    have e2 : Function.update (β := fun v => Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v))
        ((G.lev i).smul γ L) v (A.map (nt_phi (G.P.W v) ((G.lev i).act v γ))) u =
        (G.lev i).smul γ L u := Function.update_of_ne huv _ _
    exact (congrArg (fun Z => Submodule.map (nt_phi (G.P.W u) ((G.lev i).act u γ)) Z) e1).trans e2.symm
end Formalism.MainNotions.G.LatticeSystems
