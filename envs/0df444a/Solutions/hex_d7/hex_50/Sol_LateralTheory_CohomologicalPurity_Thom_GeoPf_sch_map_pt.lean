-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.GeoPf.sch_map_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:44:23.52739+00:00
-- url     : https://prove2.me/submissions/a22976fc-c085-447f-950f-9e363add33de

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_67.hex_6e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGeoPf
import Theorems.hex_aa.hex_0c.Thm_LateralTheory_CohomologicalPurity_Thom_GeoPf_vec_map_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.GeoPf
namespace LateralTheory.CohomologicalPurity.Thom.GeoPf
theorem _root_.solution {N k : ℕ} {Y X : Scheme.{0}} (f : Y ⟶ X) (v : Vec N k X) :
    sch.map f ≫ Pj.pt v = Pj.pt ((Vec.map N k f).obj v) := by
  ext n U g
  change (Functor.const (Fin (n.unop.len + 1))).obj ((Vec.map N k (g ≫ f)).obj v) =
    (Functor.const (Fin (n.unop.len + 1))).obj ((Vec.map N k g).obj ((Vec.map N k f).obj v))
  exact congrArg (Functor.const (Fin (n.unop.len + 1))).obj (vec_map_comp (show U.unop ⟶ Y from g) f v)
end LateralTheory.CohomologicalPurity.Thom.GeoPf
