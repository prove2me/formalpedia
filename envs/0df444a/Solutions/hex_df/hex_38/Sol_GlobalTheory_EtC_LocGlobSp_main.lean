-- Prove2me | solution 1 for GlobalTheory.EtC.LocGlobSp.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:02:09.513696+00:00
-- url     : https://prove2.me/submissions/b1c54cf5-7669-418f-bb06-803d4bf4d86d

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_be.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceDescentLocalEquivalenceStatement
import Definitions.hex_be.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallEtaleCechNerveResolutionOfSurjectiveStatement
import Definitions.hex_ef.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalenceOfStrictlyHenselianStaStatement
import Definitions.hex_69.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoveringsRefineOfCechConerveProperty
import Definitions.hex_0a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalenceBasicProperties
import Definitions.hex_23.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivOfStalkwiseBaseChange
import Theorems.hex_e7.hex_bc.Thm_GlobalTheory_EtC_LocGlobSp_fst_isIso
import Theorems.hex_00.hex_15.Thm_GlobalTheory_EtC_eqv_basic
import Theorems.hex_09.hex_ce.Thm_GlobalTheory_T_etaleSpace_descent_local_equivalence
import Theorems.hex_70.hex_3a.Thm_GlobalTheory_T_etale_cohomology_equivalence_of_strictly_henselian_stalks
import Theorems.hex_69.hex_77.Thm_GlobalTheory_T_smallEtale_cechNerve_resolution_of_surjective
import Theorems.hex_b1.hex_12.Thm_GlobalTheory_refines_of_coAug
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.LocGlobSp
namespace GlobalTheory.EtC.LocGlobSp
theorem _root_.solution : ∀ (R : Type) [CommRing R] (F : Shv R) (S : Scheme.{0}) (E E' : Spc) (α : E ⟶ E') (p : E' ⟶ sch.obj S), Finitary F → QcqsOver (α ≫ p) → QcqsOver p → (∀ (O : Type) [CommRing O] (s : Spec (CommRingCat.of O) ⟶ S), IsStalk O s → Eqv R ((bcMap α p).app (Over.mk s)) F) → Eqv R α F := by
  intro R _ F S E E' α p hF hq hq' hst
  let Φ : (S.Etale)ᵒᵖ ⥤ Spcᵒᵖ := (Scheme.Etale.forget S ⋙ bc (α ≫ p)).op
  let Φ' : (S.Etale)ᵒᵖ ⥤ Spcᵒᵖ := (Scheme.Etale.forget S ⋙ bc p).op
  let β : Φ' ⟶ Φ := NatTrans.op (Functor.whiskerLeft (Scheme.Etale.forget S) (bcMap α p))
  have hLG := GlobalTheory.T.etale_cohomology_equivalence_of_strictly_henselian_stalks R F S E E' α p hF hq hq' hst
  have hD := GlobalTheory.T.etaleSpace_descent_local_equivalence R F (S.Etale)ᵒᵖ (covSurj S) Φ Φ' β
    (GlobalTheory.refines_of_coAug _ (covSurj S) _ (fun U V g hg =>
      ⟨GlobalTheory.T.smallEtale_cechNerve_resolution_of_surjective R S E (α ≫ p) U V g hg, GlobalTheory.T.smallEtale_cechNerve_resolution_of_surjective R S E' p U V g hg⟩))
    (by
      intro U n x
      obtain ⟨V, h, y, hV, hs, hy⟩ := (hLG ((Scheme.Etale.forget S).obj U.unop) U.unop.prop n).1 x
      let V' : S.Etale := MorphismProperty.Over.mk ⊤ V.hom hV
      let h' : V' ⟶ U.unop := MorphismProperty.Over.homMk h.left (Over.w h) trivial
      exact ⟨op V', h'.op, hs, y, hy⟩)
    (by
      intro U n y hy
      obtain ⟨V, h, hV, hs, hy⟩ := (hLG ((Scheme.Etale.forget S).obj U.unop) U.unop.prop n).2 y hy
      let V' : S.Etale := MorphismProperty.Over.mk ⊤ V.hom hV
      let h' : V' ⟶ U.unop := MorphismProperty.Over.homMk h.left (Over.w h) trivial
      exact ⟨op V', h'.op, hs, hy⟩)
  have h1 := hD (op (Scheme.Etale.mk (𝟙 S)))
  let U0 : Over S := (Scheme.Etale.forget S).obj (Scheme.Etale.mk (𝟙 S))
  have h2 : Eqv R ((bcMap α p).app U0) F := h1
  obtain ⟨hiso, hcomp, -, -⟩ := GlobalTheory.EtC.eqv_basic R F
  have hsq : (bcMap α p).app U0 ≫ pullback.fst p (sch.map U0.hom) =
      pullback.fst (α ≫ p) (sch.map U0.hom) ≫ α := by
    simp only [bcMap, pullback.map]
    exact pullback.lift_fst _ _ _
  haveI hI : IsIso (sch.map U0.hom) := by
    change IsIso (sch.map (𝟙 S))
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  have key : Eqv R ((bcMap α p).app U0 ≫ pullback.fst p (sch.map U0.hom)) F :=
    (hcomp _ _ _ _ _).1 h2 (hiso _ _ _ (fst_isIso _ _))
  rw [hsq] at key
  exact (hcomp _ _ _ _ _).2.1 (hiso _ _ _ (fst_isIso _ _)) key
end GlobalTheory.EtC.LocGlobSp
