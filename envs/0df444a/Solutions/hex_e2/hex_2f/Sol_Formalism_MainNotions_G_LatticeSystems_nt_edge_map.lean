-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.nt_edge_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:44:31.529359+00:00
-- url     : https://prove2.me/submissions/ee931f76-7b14-4ac1-bb32-ce46132db6d3

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_99.hex_46.Thm_Formalism_MainNotions_G_LatticeSystems_nt_lat_map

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
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (p n' r : ℕ) (g : GL (Fin k) Qq) (A B : Submodule W (Fin k → Qq))
    (h : IsEdge p n' r ⟨A, B⟩) : IsEdge p n' r ⟨A.map (nt_phi W g), B.map (nt_phi W g)⟩ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨nt_lat_map g A h1, nt_lat_map g B h2, Submodule.map_mono h3, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨(p : W) • y, h4 y hy, map_smul _ _ _⟩
  · rw [← h5]
    have hf : (Submodule.comap B.subtype A).map ((nt_equivLin W g).submoduleMap B : ↥B →ₗ[W] _) =
        Submodule.comap (B.map (nt_equivLin W g : (Fin k → Qq) →ₗ[W] (Fin k → Qq))).subtype
          (A.map (nt_phi W g)) := by
      ext ⟨y, hy⟩
      constructor
      · rintro ⟨⟨x, hxB⟩, hxA, hxy⟩
        exact ⟨x, hxA, congrArg Subtype.val hxy⟩
      · rintro ⟨a, ha, hay⟩
        exact ⟨⟨a, h3 ha⟩, ha, Subtype.ext hay⟩
    exact (Nat.card_congr (Submodule.Quotient.equiv _ _ ((nt_equivLin W g).submoduleMap B) hf).toEquiv).symm
end Formalism.MainNotions.G.LatticeSystems
