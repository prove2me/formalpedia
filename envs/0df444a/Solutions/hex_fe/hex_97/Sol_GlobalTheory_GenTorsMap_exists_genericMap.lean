-- Prove2me | solution 1 for GlobalTheory.GenTorsMap.exists_genericMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:21:52.702355+00:00
-- url     : https://prove2.me/submissions/20d59ff1-4e22-4dd2-bd8d-8d0b5a86405e

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_95.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHomOfEquivariant
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LinearUniformisationTorsionIsomorphism
import Definitions.hex_8a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbedding
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_cb.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsUniquePairIff
import Definitions.hex_aa.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartImagePullback
import Theorems.hex_4c.hex_33.Thm_GlobalTheory_GenTorsMap_exists_factor
import Theorems.hex_bc.hex_36.Thm_GlobalTheory_GenTorsMap_hom_ext_points
import Theorems.hex_79.hex_e5.Thm_GlobalTheory_GenTorsMap_pow_eq_one_of_pullback
import Theorems.hex_9d.hex_09.Thm_GlobalTheory_GenTorsMap_isFinite_snd
import Theorems.hex_6d.hex_12.Thm_GlobalTheory_GenTorsMap_qkExt_of_isPullF
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_85.hex_42.Thm_GlobalTheory_DivisibleHom_exists_factor
import Theorems.hex_a8.hex_cb.Thm_GlobalTheory_EndDivisible_exists_factor
import Theorems.hex_5d.hex_05.Thm_GlobalTheory_FieldRestrictionTest_existsUnique_pair_iff
import Theorems.hex_25.hex_9d.Thm_GlobalTheory_FlatTors_torsionIso_holds
import Theorems.hex_37.hex_0d.Thm_GlobalTheory_GaloisPoints_exists_hom_of_equivariant
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_c3.hex_01.Thm_GlobalTheory_TorsionExt_qkToAkU_iff_of_qkExt
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GenTorsMap
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.GenTorsMap
theorem _root_.solution : AllFlat fun {E} _ _ _ {H} {R} _ _ _ {t} P {W} ψW k => ∀ y N p₀, PairRep ψW k y N p₀ → ∃ u : genPart (overW W N) ⟶ t.G, u ^ k = 1 ∧ ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] (x : Sp F ⟶ (genPart (overW W N)).left), OverGen F (genPart (overW W N)) x → ∀ q : QkPt P.D.toPre F k, QkPtW.IsPullF F (x ≫ (genι (overW W N)).left) p₀ q → IsImage P F k q (x ≫ u.left) := by
  intro E _ _ _ H R _ _ _ _ hR t P W hW _ ψW k hk y N p₀ hN
  let K := FractionRing R
  let C := AlgebraicClosure K
  let X : Over (Sp K) := Over.mk (pullback.snd (overW W N).hom (jK R))
  have hX : IsFinite X.hom := isFinite_snd hW N hN.1.1
  have hE : Etale X.hom := hN.1.2.2
  obtain ⟨f, hf, -⟩ := torsionIso_holds E H R _ hR t P C k hk
  have hq : ∀ x : TFK (R := R) C ⟶ X, ∃ q : QkPt P.D.toPre C k,
      QkPtW.IsPullF C (x.left ≫ pullback.fst (overW W N).hom (jK R)) p₀ q := fun x => by
    refine ((FieldRestrictionTest.existsUnique_pair_iff _ p₀).2 ?_).exists
    refine (Category.assoc _ _ _).trans ((congrArg (x.left ≫ ·) pullback.condition).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ jK R) (Over.w x))
  choose q hq using hq
  have hext := TorsionExt.qkToAkU_iff_of_qkExt firstFiveLaws R _ hR P.D P.A t.G t.semi P.U C
  obtain ⟨u, hu⟩ := GaloisPoints.exists_hom_of_equivariant K X P.A.A hX hE (fun x => f (q x)) (fun σ x x' e => by
    let a : TFK (R := R) C ⟶ P.A.A := Over.homMk (spMap σ.toAlgHom.toRingHom ≫ (f (q x)).left) (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w (f (q x)))).trans ?_)
      refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
      ext c
      exact σ.commutes c)
    have h := (hext C σ.toAlgHom k hk (q x) (q x') (f (q x)) a
      (qkExt_of_isPullF _ ((congrArg (· ≫ _) e).trans (Category.assoc _ _ _)) (hq x) (hq x')) rfl).1
      ((hf _ _).2 rfl)
    exact (congrArg (·.left) ((hf _ _).1 h)).symm)
  have hk1 : u ^ k = 1 := by
    have : IsSeparated P.A.A.hom := by
      have := P.U.separated
      rw [← Over.w P.U.gen.inv]
      have : IsSeparated ((Over.pullback (jK R)).obj t.G).hom :=
        inferInstanceAs (IsSeparated (pullback.snd t.G.hom (jK R)))
      infer_instance
    refine hom_ext_points hX hE this _ _ fun x => ?_
    obtain ⟨w, hw⟩ := P.U.ext
    rw [MonObj.comp_one, MonObj.comp_pow, hu]
    exact ((hf (q x) _).2 rfl w hw).1
  let v : genPart (overW W N) ⟶ t.G :=
    Over.homMk (u.left ≫ P.U.gen.inv.left ≫ pullback.fst t.G.hom (jK R)) (by
      refine Eq.trans ?_ (pullback.condition (f := (overW W N).hom) (g := jK R)).symm
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ jK R) ((Category.assoc _ _ _).symm.trans (Over.w (u ≫ P.U.gen.inv))))
  refine ⟨v, ?_, fun F _ _ _ x hx q' hq' => ?_⟩
  · refine pow_eq_one_of_pullback (jK R) t.G (u ≫ P.U.gen.inv) v (𝟙 _)
      ((Category.id_comp _).trans pullback.condition.symm)
      ((Category.assoc _ _ _).symm.trans (Category.id_comp _).symm) k ?_
    haveI := P.U.gen_hom
    haveI : IsMonHom P.U.gen.inv := inferInstance
    rw [← MonObj.pow_comp, hk1, MonObj.one_comp]
  · have hx' : x ≫ X.hom = spMap (algebraMap K F) := by
      have : Mono (jK R) := by
        have : Epi (CommRingCat.ofHom (algebraMap R K)) := IsLocalization.epi (nonZeroDivisors R) K
        exact inferInstanceAs (Mono (Scheme.Spec.map (CommRingCat.ofHom (algebraMap R K)).op))
      rw [← cancel_mono (jK R), Category.assoc]
      exact (congrArg (x ≫ ·) pullback.condition.symm).trans hx
    obtain ⟨σ, x', e⟩ := exists_factor X hX F x hx'
    let a : TFK (R := R) F ⟶ P.A.A := (Over.homMk x hx' : TFK (R := R) F ⟶ X) ≫ u
    refine ⟨a, Category.assoc _ _ _, ?_⟩
    refine (hext F σ k hk (q x') q' (f (q x')) a
      (qkExt_of_isPullF _ ((congrArg (· ≫ _) e).trans (Category.assoc _ _ _)) (hq x') hq') ?_).1 ((hf _ _).2 rfl)
    rw [← hu x']
    exact (congrArg (· ≫ u.left) e).trans (Category.assoc _ _ _)
end GlobalTheory.GenTorsMap
