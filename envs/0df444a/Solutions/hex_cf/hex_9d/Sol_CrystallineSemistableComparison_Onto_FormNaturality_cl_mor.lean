-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.FormNaturality.cl_mor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:27:13.080454+00:00
-- url     : https://prove2.me/submissions/168afc1c-5850-4cd2-8479-273b442ab39a

import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
import Definitions.hex_2a.hex_09.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_OmNatB
import Theorems.hex_32.hex_87.Thm_CrystallineSemistableComparison_Onto_FormNaturality_ev_mor
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.FormNaturality
variable {K : Type} [Field K] {Z Y : Scheme.{0}} {p : Z ⟶ Spec (CommRingCat.of K)}
  {q : Y ⟶ Spec (CommRingCat.of K)}
namespace CrystallineSemistableComparison.Onto.FormNaturality
theorem _root_.solution (u : Y ⟶ Z) (hu : u ≫ p = q) {V : Z.Opens} {V' : Y.Opens} (hV : V' ≤ u ⁻¹ᵁ V)
    (h : ∀ T, inU q V' T → inU p V ((smS u hu).G.obj T)) (T : (inU q V').FullSubcategory) (g : Sec p V) :
    (cl p V).v ⟨(smS u hu).G.obj T.obj, h _ T.property⟩ g = (cl q V').v T (phi u hu hV g) :=
  congrArg (fun x : T.obj.B ⧸ T.obj.J => (Ideal.Quotient.mk_surjective (I := T.obj.J) x).choose)
    (ev_mor u hu hV T.obj T.property (h _ T.property) g)
end CrystallineSemistableComparison.Onto.FormNaturality
