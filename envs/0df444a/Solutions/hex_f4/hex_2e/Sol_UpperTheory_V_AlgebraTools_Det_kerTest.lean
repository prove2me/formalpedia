-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.Det.kerTest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:34:28.192219+00:00
-- url     : https://prove2.me/submissions/7339aa55-8969-4c0f-b1d1-a0bac4f228cb

import Definitions.hex_76.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_RepAlg
import Definitions.hex_58.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_InjTest
import Definitions.hex_a4.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_RepApi
import Definitions.hex_8d.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_KerTest
import Theorems.hex_53.hex_8d.Thm_UpperTheory_V_AlgebraTools_Det_injTest
import Theorems.hex_fb.hex_02.Thm_UpperTheory_V_AlgebraTools_Det_repApi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial UpperTheory.V.W
namespace UpperTheory.V.AlgebraTools.Det
theorem _root_.solution :
    ∀ {n : ℕ} {A G : Type} [CommRing A] [Group G] {X : Type} (K : X → Type) [∀ x, CommRing (K x)] (f : ∀ x, A →+* K x)
    (ρ : ∀ x, G →* Matrix (Fin n) (Fin n) (K x)) (D : GDet n A G),
    (∀ a, (∀ x, f x a = 0) → a = 0) → (∀ x, D.map (f x) = GDet.ofRep (ρ x)) →
    ∀ y : MonoidAlgebra A G, (∀ x, GDet.repAlg (ρ x) (K x) (MonoidAlgebra.mapRingHom G (f x) y) = 0) → D.Kills y := by
  intro n A G _ _ X K _ f ρ D hf hD y hy
  refine (UpperTheory.V.AlgebraTools.Det.injTest K f hf).2 D y fun x => ?_
  rw [hD x]
  exact (UpperTheory.V.AlgebraTools.Det.repApi (ρ x)).2.2.2.2.1 _ (hy x)
end UpperTheory.V.AlgebraTools.Det
