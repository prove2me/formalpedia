-- Prove2me | solution 1 for LateralTheory.E.LocSlicePf.gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:42:40.63084+00:00
-- url     : https://prove2.me/submissions/44dc7810-ea2e-471f-83a3-f8e065d272de

import Definitions.hex_5b.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_LeafLocPf
import Definitions.hex_2a.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_LocalSlices

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 HomologicalComplex
open LateralTheory LateralTheory.E LateralTheory.E.LocSlicePf
variable {C D : Type*} [Category* C] [Category* D]
variable [Abelian C] [Abelian D]
namespace LateralTheory.E.LocSlicePf
theorem _root_.solution (P : C ⥤ D) [P.Additive] [P.PreservesInjectiveObjects] [P.PreservesHomology]
    {A : Type*} [Category* A] [Abelian A] (E : D ⥤ A) [E.Additive] {F G : C}
    (I : InjectiveResolution F) (J : InjectiveResolution G) (e : P.obj F ≅ P.obj G) (n : ℤ) :
    Nonempty ((((P ⋙ E).mapHomologicalComplex _).obj I.cochainComplex).homology n ≅
      (((P ⋙ E).mapHomologicalComplex _).obj J.cochainComplex).homology n) := by
  let h1 := hEq e (mapInj P I) (mapInj P J)
  let h2 := hExt h1 ComplexShape.embeddingUpNat
  let h3 := (HomotopyEquiv.ofIso (extIso P I.cocomplex ComplexShape.embeddingUpNat)).trans
    (h2.trans (HomotopyEquiv.ofIso (extIso P J.cocomplex ComplexShape.embeddingUpNat).symm))
  exact ⟨(E.mapHomotopyEquiv h3).toHomologyIso n⟩
end LateralTheory.E.LocSlicePf
