-- Prove2me | solution 1 for UpperTheory.P2.prod_sx_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:46:33.048022+00:00
-- url     : https://prove2.me/submissions/4cbb3b5a-8265-497e-b6e4-de802fd60b01

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.P2
namespace UpperTheory.P2
theorem _root_.solution {A B : Spc} {p : ℕ} {T : Scheme.{0}} {x y : Sx (A ⨯ B) p T}
    (h1 : x.map prod.fst = y.map prod.fst) (h2 : x.map prod.snd = y.map prod.snd) : x = y := by
  let G : Spc ⥤ Type := (evaluation _ _).obj (op (SimplexCategory.mk p)) ⋙ (evaluation _ _).obj (op T)
  have l := mapIsLimitOfPreservesOfIsLimit G _ _ (prodIsProd A B)
  have := BinaryFan.IsLimit.hom_ext l (W := PUnit) (f := TypeCat.ofHom fun _ => x) (g := TypeCat.ofHom fun _ => y)
    (by ext; exact h1) (by ext; exact h2)
  exact ConcreteCategory.congr_hom this PUnit.unit
end UpperTheory.P2
