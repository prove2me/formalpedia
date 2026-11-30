-- Prove2me | solution 1 for PositivityTheory.HtPt.Mh.chi_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:42:46.096909+00:00
-- url     : https://prove2.me/submissions/5485e957-9fcc-4f5b-a85d-4afd58805a72

import Mathlib
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_7b.hex_87.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MhBase
import Definitions.hex_75.hex_70.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MhTorusA
import Theorems.hex_e5.hex_0c.Thm_PositivityTheory_HtPt_Mh_pb_ext
import Theorems.hex_0c.hex_2f.Thm_PositivityTheory_HtPt_Mh_pb_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mh
open scoped CategoryTheory.Obj
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X]
namespace PositivityTheory.HtPt.Mh
theorem _root_.solution {Y : Scheme.{0}} {g h : Y ⟶ (splitTorus S X).left}
    (w : g ≫ (splitTorus S X).hom = h ≫ (splitTorus S X).hom) (e : ∀ x, chi g x = chi h x) : g = h := by
  refine pullback.hom_ext (f := (splitTorusAff ZU X).hom) (g := toZ S) ?_ w
  refine pb_ext (j := g ≫ torFst S X) (j' := h ≫ torFst S X) (RingHom.congr_fun ?_)
  refine AddMonoidAlgebra.ringHom_ext (fun r => ?_) fun m => e (Multiplicative.ofAdd m)
  have e1 : ∀ k : Y ⟶ (splitTorus S X).left, pb (k ≫ torFst S X) (AddMonoidAlgebra.single 0 r) = pb (toZ Y) r := by
    intro k
    refine (pb_spec (k ≫ torFst S X) (algebraMap ZU.{0} (AddMonoidAlgebra ZU.{0} X)) r).symm.trans ?_
    congr 2
    exact specULiftZIsTerminal.hom_ext _ _
  rw [e1, e1]
end PositivityTheory.HtPt.Mh
