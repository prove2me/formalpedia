-- Prove2me | solution 1 for GlobalTheory.EtC.contCone_bc_sch_qcqs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:26:34.153491+00:00
-- url     : https://prove2.me/submissions/a1899f9a-cc20-4398-a83c-4c15d2bce24d

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_2a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContConeOfQcqsAffineStatement
import Definitions.hex_16.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyContinuousBaseChangeOfLevelsStatement
import Definitions.hex_4f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfEtaleCohomologyEquivalenceDiagram
import Definitions.hex_17.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackSchBc
import Definitions.hex_0a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalenceBasicProperties
import Definitions.hex_c1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitarySheafContinuousBaseChangeLevelwiseQcqs
import Theorems.hex_74.hex_e5.Thm_GlobalTheory_EtC_ContCone_iff_of_eqv
import Theorems.hex_f3.hex_9f.Thm_GlobalTheory_EtC_bc_sch_iso
import Theorems.hex_00.hex_15.Thm_GlobalTheory_EtC_eqv_basic
import Theorems.hex_33.hex_55.Thm_GlobalTheory_T_contCone_of_isLimit_of_qcqs_affine_transitions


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
theorem _root_.solution (R : Type) [CommRing R] (F : Shv R) (hF : Finitary F) (S X : Scheme.{0})
    (r : X ⟶ S) (hqc : QuasiCompact r) (hqs : QuasiSeparated r) (I : Type) [SmallCategory I] [IsCofiltered I]
    (G : I ⥤ Over S) (c : Cone G) (hc : IsLimit c) (hG : ∀ i, IsAffine (G.obj i).left) :
    ContCone R F ((bc (sch.map r)).mapCone c) := by
  obtain ⟨e, -⟩ := GlobalTheory.EtC.bc_sch_iso S X r
  let H : Over S ⥤ Scheme.{0} := Over.pullback r ⋙ Over.forget X
  have hl : IsLimit (H.mapCone c) := isLimitOfPreserves H hc
  have hcomp : ∀ i, CompactSpace ((G ⋙ H).obj i) := by
    intro i
    haveI := hG i
    haveI : QuasiCompact (pullback.fst (G.obj i).hom r) := MorphismProperty.of_isPullback (P := @QuasiCompact) (IsPullback.of_hasPullback (G.obj i).hom r).flip hqc
    have hc' := QuasiCompact.compactSpace_of_compactSpace (pullback.fst (G.obj i).hom r)
    exact hc'
  have hqsp : ∀ i, QuasiSeparatedSpace ((G ⋙ H).obj i) := by
    intro i
    haveI := hG i
    haveI : QuasiSeparated (pullback.fst (G.obj i).hom r) := MorphismProperty.of_isPullback (P := @QuasiSeparated) (IsPullback.of_hasPullback (G.obj i).hom r).flip hqs
    have hs' := quasiSeparatedSpace_of_quasiSeparated (pullback.fst (G.obj i).hom r)
    exact hs'
  have haff : ∀ (i j : I) (f : i ⟶ j), IsAffineHom ((G ⋙ H).map f) := by
    intro i j f
    haveI := hG i
    haveI := hG j
    have hsq : IsPullback ((G ⋙ H).map f) (pullback.fst (G.obj i).hom r) (pullback.fst (G.obj j).hom r)
        (G.map f).left := by
      refine IsPullback.of_right (h₁₂ := pullback.snd (G.obj j).hom r) (h₂₂ := (G.obj j).hom) (v₁₃ := r) ?_ ?_ ?_
      · have e1 : (G ⋙ H).map f ≫ pullback.snd (G.obj j).hom r = pullback.snd (G.obj i).hom r := by
          exact pullback.lift_snd _ _ _
        have e2 : (G.map f).left ≫ (G.obj j).hom = (G.obj i).hom := Over.w (G.map f)
        have key : ∀ {P₁ P₂ P₃ P₄ : Scheme.{0}} {l : P₁ ⟶ P₃} {rr : P₂ ⟶ P₄} {a a' : P₁ ⟶ P₂} {b b' : P₃ ⟶ P₄},
            a = a' → b = b' → IsPullback a' l rr b' → IsPullback a l rr b := by
          rintro _ _ _ _ _ _ _ _ _ _ rfl rfl h; exact h
        exact key e1 e2 (IsPullback.of_hasPullback (G.obj i).hom r).flip
      · exact pullback.lift_fst _ _ _
      · exact (IsPullback.of_hasPullback (G.obj j).hom r).flip
    exact MorphismProperty.of_isPullback (P := @IsAffineHom) hsq.flip (isAffineHom_of_isAffine _)
  have h1 : ContCone R F (sch.mapCone (H.mapCone c)) :=
    GlobalTheory.T.contCone_of_isLimit_of_qcqs_affine_transitions R F hF I (G ⋙ H) (H.mapCone c) hl hcomp hqsp haff
  have hb := GlobalTheory.EtC.eqv_basic R F
  refine (GlobalTheory.EtC.ContCone.iff_of_eqv R F I (G ⋙ H ⋙ sch) (G ⋙ bc (sch.map r)) (sch.mapCone (H.mapCone c))
    ((bc (sch.map r)).mapCone c) (Functor.whiskerLeft G e.hom) (e.hom.app c.pt) ?_ ?_ ?_).1 h1
  · intro i
    exact e.hom.naturality (c.π.app i)
  · intro i
    exact hb.1 _ _ _ inferInstance
  · exact hb.1 _ _ _ inferInstance
end GlobalTheory.EtC
