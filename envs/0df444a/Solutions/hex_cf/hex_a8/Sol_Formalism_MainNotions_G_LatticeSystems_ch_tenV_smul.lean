-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.ch_tenV_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:34:13.251921+00:00
-- url     : https://prove2.me/submissions/f30b208e-38ab-4309-876f-f331a8ac60a2

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (c : G.O)
    (M M' : ∀ u, Submodule G.O (MvPolynomial (Fin (G.P.n' u) × (Fin (G.P.m + 1) × Fin (G.P.m + 1))) G.Kf))
    (hv : ∀ x ∈ M v, c • x ∈ M' v) (hu : ∀ u, u ≠ v → M u ≤ M' u) (X : G.P.Xsp) (hX : X ∈ G.P.tenV M) :
    c • X ∈ G.P.tenV M' := by
  classical
  unfold Places.tenV at hX ⊢
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨F, hF, rfl⟩ := hX
    apply Submodule.subset_span
    refine ⟨Function.update F v (c • F v), ?_, ?_⟩
    · intro u
      by_cases huv : u = v
      · subst huv
        rw [Function.update_self]
        exact hv _ (hF u)
      · rw [Function.update_of_ne huv]
        exact hu u huv (hF u)
    · have h1 : (fun u => G.P.vEmb u (Function.update F v (c • F v) u)) =
          Function.update (fun u => G.P.vEmb u (F u)) v (G.P.vEmb v (c • F v)) := by
        funext u
        exact Function.apply_update (fun u => G.P.vEmb u) F v (c • F v) u
      have h2 : ∏ u, G.P.vEmb u (F u) =
          G.P.vEmb v (F v) * ∏ u ∈ Finset.univ \ {v}, G.P.vEmb u (F u) := by
        have := Finset.prod_update_of_mem (Finset.mem_univ v) (fun u => G.P.vEmb u (F u))
          (G.P.vEmb v (F v))
        rw [Function.update_eq_self] at this
        exact this
      have h3 : G.P.vEmb v (c • F v) = c • G.P.vEmb v (F v) :=
        (G.P.vEmb v).toLinearMap.map_smul_of_tower c (F v)
      calc c • ∏ u, G.P.vEmb u (F u)
          = (c • G.P.vEmb v (F v)) * ∏ u ∈ Finset.univ \ {v}, G.P.vEmb u (F u) := by
            rw [h2, smul_mul_assoc]
        _ = ∏ u, Function.update (fun u => G.P.vEmb u (F u)) v (G.P.vEmb v (c • F v)) u := by
            rw [Finset.prod_update_of_mem (Finset.mem_univ v), h3]
        _ = ∏ u, G.P.vEmb u (Function.update F v (c • F v) u) := by
            rw [← h1]
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ a hx
end Formalism.MainNotions.G.LatticeSystems
