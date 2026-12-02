-- Prove2me | solution 1 for GlobalTheory.EtC.wExact_of_finiteType_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:27:50.049917+00:00
-- url     : https://prove2.me/submissions/b44701a2-97be-460d-b31d-9af765340efd

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e2.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleFaithfullyFlatFilteredColimitFiniteTypeStatement
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsColimitLeftFuncAndCechConerveLevels
import Definitions.hex_10.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechConerveObjFiniteTypeInt
import Definitions.hex_6a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WExactColimit
import Definitions.hex_67.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WExactCongr
import Definitions.hex_d1.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoalternatingExactOfFiniteTypeIsoFilteredColimit
import Theorems.hex_05.hex_99.Thm_GlobalTheory_EtC_WExactColim_wExact_colimit
import Theorems.hex_28.hex_31.Thm_GlobalTheory_EtC_isColimit_leftFunc_and_cechConerve_levels
import Theorems.hex_5b.hex_ed.Thm_GlobalTheory_EtC_wExact_congr
import Theorems.hex_86.hex_a0.Thm_GlobalTheory_T_etaleFaithfullyFlat_filtered_colimit_finiteType
import Theorems.hex_1b.hex_22.Thm_GlobalTheory_cechConerve_obj_finiteType_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
namespace GlobalTheory.EtC
theorem _root_.solution (N M : CommRingCat.{0} ⥤ AddCommGrpCat.{1}) (ε : N ⟶ M)
    (hN : PreservesFilteredColimitsOfSize.{0, 0} N)
    (hε : ∀ A : CommRingCat.{0}, Algebra.FiniteType ℤ A → IsIso (ε.app A))
    (hM : ∀ (A B : CommRingCat.{0}) (g : A ⟶ B), EtFF g → WExact M (coAug g)) :
    ∀ (A B : CommRingCat.{0}) (g : A ⟶ B), EtFF g → WExact N (coAug g) := by
  intro A B g hg
  obtain ⟨J, _, _, D, ι, ⟨hc⟩, hD⟩ := GlobalTheory.T.etaleFaithfullyFlat_filtered_colimit_finiteType A B g hg
  obtain ⟨⟨hU⟩, hX⟩ := GlobalTheory.EtC.isColimit_leftFunc_and_cechConerve_levels J D _ hc
  refine GlobalTheory.EtC.WExactColim.wExact_colimit CommRingCat.{0} N hN J (D ⋙ Arrow.leftFunc)
    (D ⋙ CosimplicialObject.cechConerve) (coAugNat D) (Arrow.leftFunc.mapCocone (Cocone.mk (Arrow.mk g) ι))
    (CosimplicialObject.cechConerve.mapCocone (Cocone.mk (Arrow.mk g) ι)) (coAug g) hU (fun k => hX k) ?_ ?_
  · intro j
    have h := (CosimplicialObject.augmentedCechConerve.map (ι.app j)).w
    exact h.symm
  · intro j
    obtain ⟨hj, hl, hr⟩ := hD j
    refine (GlobalTheory.EtC.wExact_congr CommRingCat.{0} _ _ (coAug (D.obj j).hom) N M ε (hε _ hl) (fun k => hε _ ?_)).2
      (hM _ _ _ hj)
    exact GlobalTheory.cechConerve_obj_finiteType_int _ _ (D.obj j).hom hr k
end GlobalTheory.EtC
