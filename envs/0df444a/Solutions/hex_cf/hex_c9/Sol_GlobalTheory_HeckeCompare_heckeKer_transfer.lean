-- Prove2me | solution 1 for GlobalTheory.HeckeCompare.heckeKer_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:34:31.132582+00:00
-- url     : https://prove2.me/submissions/bf6241b6-ab40-4dd4-a474-408b6f7ea394

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_45.hex_8e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_HeckeIsogenyKernels
import Definitions.hex_11.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NatCastMemConj
import Definitions.hex_05.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsPullCubicalOfIso
import Definitions.hex_e0.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfProper
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_1c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LambdaBundleIsoOfPrimeToPWeilPairings
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LocallyQuasiFiniteOfFiniteGeometricPoints
import Definitions.hex_38.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsogenyOfSurjectivePolAV
import Definitions.hex_ce.hex_58.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteSurjectiveOfPoints
import Theorems.hex_f1.hex_c5.Thm_GlobalTheory_HeckeCompare_exists_fibre_equiv
import Theorems.hex_de.hex_aa.Thm_GlobalTheory_HeckePoint_unitOn_one
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.HeckeCompare
open GlobalTheory.IndefiniteRowSideFullHecke.HeckeIsogenyKernels GlobalTheory.HeckePoint GlobalTheory.CechPic
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
variable {B : Type} [CommRing B] {b : Base l B} {X : Scheme.{0}} {sX : X ⟶ Sp B} {k : Type} [Field k]
  {s : Sp k ⟶ Sp B}
namespace GlobalTheory.HeckeCompare
theorem _root_.solution {u : Obj D l b sX} {o : Obj D l b s} {y : Sp k ⟶ X} (m : ObjMap o u y)
    {C' : Subgroup (Pts o.t)} {C : Subgroup (Over.mk y ⟶ u.t.G)} (h : SamePoints m C' C) (P : Ideal (𝓞 E))
    (p i : ℕ) : u.t.HeckeKer (Over.mk y) D P p i C ↔ o.t.HeckeKer (𝟙_ _) D P p i C' := by
  obtain ⟨ρ, -, e₀, -, -, e₃, e₄, -⟩ := exists_fibre_equiv u m
  have mem : ∀ x, x ∈ C' ↔ ρ x ∈ C := fun x => h x _ (e₀ x)
  have tor : ∀ J x, x ∈ o.t.tors (𝟙_ _) J ↔ ρ x ∈ u.t.tors (Over.mk y) J := fun J x =>
    forall₂_congr fun a _ => by rw [← e₃, map_eq_one_iff _ ρ.injective]
  have wl : ∀ (n : ℤ) x x', Out.WeilIs o.t.G o.t.PP.L n x x' 1 ↔ Out.WeilIs u.t.G u.t.PP.L n (ρ x) (ρ x') 1 :=
    fun n x x' => (iff_of_eq (congrArg (Out.WeilIs o.t.G o.t.PP.L n x x') unitOn_one)).symm.trans ((e₄ n x x' 1).trans
      (iff_of_eq (congrArg (Out.WeilIs u.t.G u.t.PP.L n (ρ x) (ρ x')) unitOn_one)))
  have c₁ : Nat.card C' = Nat.card C := Nat.card_congr (ρ.toEquiv.subtypeEquiv mem)
  have c₂ : ∀ J, Nat.card (o.t.tors (𝟙_ _) J) = Nat.card (u.t.tors (Over.mk y) J) := fun J =>
    Nat.card_congr (ρ.toEquiv.subtypeEquiv (tor J))
  have c₃ : ∀ J, Nat.card ((C' : Set (Pts o.t)) ∩ o.t.tors (𝟙_ _) J : Set (Pts o.t)) =
      Nat.card ((C : Set (Over.mk y ⟶ u.t.G)) ∩ u.t.tors (Over.mk y) J : Set (Over.mk y ⟶ u.t.G)) := fun J =>
    Nat.card_congr (ρ.toEquiv.subtypeEquiv fun x => and_congr (mem x) (tor J x))
  unfold SAB.HeckeKer
  rw [c₁, c₂, c₃]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl)))
  · rw [ρ.surjective.forall]
    exact forall_congr' fun x => imp_congr (mem x).symm (forall_congr' fun a => by rw [← e₃, mem])
  · refine forall₂_congr fun J _ => ?_
    rw [Set.subset_def, Set.subset_def, ρ.surjective.forall]
    exact forall_congr' fun x => imp_congr (tor J x).symm (mem x).symm
  · rw [Set.subset_def, Set.subset_def, ρ.surjective.forall]
    exact forall_congr' fun x => imp_congr (mem x).symm (tor _ x).symm
  · rw [ρ.surjective.forall]
    refine forall_congr' fun x => imp_congr (mem x).symm ?_
    rw [ρ.surjective.forall]
    exact forall_congr' fun x' => imp_congr (mem x').symm (wl _ x x').symm
end GlobalTheory.HeckeCompare
