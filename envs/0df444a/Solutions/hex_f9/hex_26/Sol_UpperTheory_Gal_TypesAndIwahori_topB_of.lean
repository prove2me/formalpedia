-- Prove2me | solution 1 for UpperTheory.Gal.TypesAndIwahori.topB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:55:52.720625+00:00
-- url     : https://prove2.me/submissions/92a27291-e976-431e-b8d1-0badda6dbc14

import Mathlib
import Definitions.hex_78.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IwahoriTypeSupport_TorusScalar
import Definitions.hex_ff.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameParahoricRepSplitsAsProduct
import Definitions.hex_45.hex_d0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IwahoriTypeSupport_SuppOfTypeOf
import Theorems.hex_79.hex_1b.Thm_UpperTheory_Gal_TypesAndIwahori_lifts
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TypesAndIwahori
namespace UpperTheory.Gal.TypesAndIwahori
theorem _root_.solution (h1 : JacOfType) (h2 : GrpFacts) (h3 : JacProd) : TopB := by
  intro k _ _ _ _ _ N s d hd hpos V _ _ π hsm hirr θ hinj hθ
  choose μ hμ using fun a => (lifts k).2.1 (θ a)
  have hsmooth : ∀ a, IsSmoothChar (μ a) := fun a => (lifts k).1 _ _ (hμ a)
  have hf := h2 k s θ μ hinj hμ
  let G : UpperTheory.TNZ.Grp k N :=
    { s := s, d := d, pos := hpos, hd := hd, μ := μ, smooth := hsmooth,
      dist := fun a b hab => (hf a b hab).1,
      ball := fun a a' b' b h1 h2 h3 => by
        rw [(hf a' b' h2.ne).2, (hf a b (by intro h; subst h; omega)).2] }
  obtain ⟨y, hy0, hy⟩ := h1 k N s d (stdBlocks d hd) V π hsm hirr θ μ hμ hθ
  exact ⟨μ, fun a => ⟨hsmooth a, hμ a⟩, h3 k N G V π hsm hirr ⟨y, hy0, hy⟩⟩
end UpperTheory.Gal.TypesAndIwahori
