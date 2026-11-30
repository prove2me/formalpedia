-- Prove2me | solution 1 for UpperTheory.P2.prod_sx_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:45:25.162878+00:00
-- url     : https://prove2.me/submissions/4a71fe74-9293-432b-b821-4de164356917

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
theorem _root_.solution {A B : Spc} {p : ℕ} {T : Scheme.{0}} (a : Sx A p T) (b : Sx B p T) :
    ∃ x : Sx (A ⨯ B) p T, x.map prod.fst = a ∧ x.map prod.snd = b := by
  let G : Spc ⥤ Type := (evaluation _ _).obj (op (SimplexCategory.mk p)) ⋙ (evaluation _ _).obj (op T)
  have l := mapIsLimitOfPreservesOfIsLimit G _ _ (prodIsProd A B)
  obtain ⟨m, h1, h2⟩ := BinaryFan.IsLimit.lift' l (W := PUnit) (TypeCat.ofHom fun _ => a) (TypeCat.ofHom fun _ => b)
  exact ⟨m PUnit.unit, ConcreteCategory.congr_hom h1 PUnit.unit, ConcreteCategory.congr_hom h2 PUnit.unit⟩
end UpperTheory.P2
