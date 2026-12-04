-- Prove2me | solution 1 for GlobalTheory.SS.MaxTorus.exists_quot_no_cocharacter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:38:04.540686+00:00
-- url     : https://prove2.me/submissions/856d8b45-af21-4fd0-a496-f2f6900a4682

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_6a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitTorusImageFactorQuotientGoodOpenStatement
import Definitions.hex_ee.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSmoothTorusQuotientOfGoodOpenCoverStatement
import Definitions.hex_29.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLiftOneParameterQuotientTorusStatement
import Definitions.hex_c5.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusQuotientNoCocharacter
import Theorems.hex_2e.hex_d1.Thm_GlobalTheory_SS_MaxTorus_exists_inv
import Theorems.hex_6c.hex_2b.Thm_GlobalTheory_SplitTorus_torusMap_comp
import Theorems.hex_52.hex_5a.Thm_GlobalTheory_SplitTorus_torusMap_id
import Theorems.hex_12.hex_3f.Thm_GlobalTheory_SplitTorus_torusMap_zero
import Theorems.hex_e5.hex_8a.Thm_GlobalTheory_T_exists_lift_oneParameter_quotient_torus
import Theorems.hex_fb.hex_91.Thm_GlobalTheory_T_exists_smooth_torus_quotient_of_goodOpen_cover
import Theorems.hex_9e.hex_4d.Thm_GlobalTheory_T_splitTorus_image_factor_quotient_goodOpen
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_ce.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_dim_of_preconnected
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.MaxTorus
open GlobalTheory.SplitTorus
namespace GlobalTheory.SS.MaxTorus
theorem _root_.solution : ∀ (k : Type) [Field k] [IsAlgClosed k] (G : Over (Sp k)) [GrpObj G], SmConn G → ∃ (X : Type) (_ : AddCommGroup X) (_ : Module.Free ℤ X) (_ : Module.Finite ℤ X) (B : Over (Sp k)) (_ : GrpObj B) (i : splitTorus (Sp k) X ⟶ G) (q : G ⟶ B), IsQuot i q ∧ ∀ f : Gm (Sp k) ⟶ B, IsMonHom f → f = 1 := by
  classical
  intro k _ _ G _ hG
  obtain ⟨hc, hsm, hsep, hqc, hgc⟩ := id hG
  have : ConnectedSpace G.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton G.hom
  obtain ⟨g, hg⟩ := exists_dim_of_preconnected G.hom (Classical.arbitrary _)
  let P : ℕ → Prop := fun n => ∃ (X : Type) (_ : AddCommGroup X) (_ : Module.Free ℤ X) (_ : Module.Finite ℤ X)
    (i : splitTorus (Sp k) X ⟶ G), IsMonHom i ∧ (∀ x : G.left, ∃ V, x ∈ V ∧ GoodOpen i V) ∧ Module.finrank ℤ X = n
  have hb : ∀ n, P n → n ≤ g := by
    rintro _ ⟨X, _, _, _, i, hi, hV, rfl⟩
    obtain ⟨B, _, q, -, hd⟩ := GlobalTheory.T.exists_smooth_torus_quotient_of_goodOpen_cover k G hG X i hi hV
    obtain ⟨a, -, ha⟩ := hd g hg
    omega
  obtain ⟨n₀, h₀⟩ : ∃ n, P n := by
    obtain ⟨X', _, _, _, i', ρ, h1, -, -, -, hV⟩ := GlobalTheory.T.splitTorus_image_factor_quotient_goodOpen k G hG PUnit 1
      (inferInstanceAs (IsMonHom (toUnit _ ≫ η[G])))
    exact ⟨_, X', _, ‹_›, ‹_›, i', h1, hV, rfl⟩
  obtain ⟨X, _, _, _, i, hi, hV, hn⟩ : P (Nat.findGreatest P g) := Nat.findGreatest_spec (hb _ h₀) h₀
  obtain ⟨B, _, q, hq, -⟩ := GlobalTheory.T.exists_smooth_torus_quotient_of_goodOpen_cover k G hG X i hi hV
  refine ⟨X, _, inferInstance, inferInstance, B, _, i, q, hq, fun f hf => ?_⟩
  obtain ⟨j, hj, rfl⟩ := GlobalTheory.T.exists_lift_oneParameter_quotient_torus k G hG X B i q hq f hf
  obtain ⟨-, hqm, -, -, -, hpb, -⟩ := hq
  have : Mono (η[B]) := ⟨fun a b _ => toUnit_unique a b⟩
  have : Mono i := hpb.mono_fst_of_mono
  let φ : splitTorus (Sp k) (X × ULift.{0} ℤ) ⟶ G :=
    (torusMap _ (AddMonoidHom.inl X (ULift.{0} ℤ)) ≫ i) * (torusMap _ (AddMonoidHom.inr X (ULift.{0} ℤ)) ≫ j)
  obtain ⟨X', _, _, _, i', ρ, h1, h2, -, h3, hV'⟩ := GlobalTheory.T.splitTorus_image_factor_quotient_goodOpen k G hG (X × ULift.{0} ℤ) φ
    (by simp only [φ]; rw [Hom.mul_def]; infer_instance)
  have hr : Module.finrank ℤ X' ≤ Module.finrank ℤ X := by
    have hP : P (Module.finrank ℤ X') := ⟨X', _, ‹_›, ‹_›, i', h1, hV', rfl⟩
    rw [hn]
    exact Nat.le_findGreatest (hb _ hP) hP
  have e1 : torusMap _ (AddMonoidHom.fst X (ULift.{0} ℤ)) ≫ φ = i := by
    simp only [φ, MonObj.comp_mul, ← Category.assoc, ← torusMap_comp, AddMonoidHom.fst_comp_inl,
      AddMonoidHom.fst_comp_inr, torusMap_id, torusMap_zero, Category.id_comp, MonObj.one_comp, _root_.mul_one]
  have e2 : torusMap _ (AddMonoidHom.snd X (ULift.{0} ℤ)) ≫ φ = j := by
    simp only [φ, MonObj.comp_mul, ← Category.assoc, ← torusMap_comp, AddMonoidHom.snd_comp_inl,
      AddMonoidHom.snd_comp_inr, torusMap_id, torusMap_zero, Category.id_comp, MonObj.one_comp, _root_.one_mul]
  let σ := torusMap _ (AddMonoidHom.fst X (ULift.{0} ℤ)) ≫ ρ
  have e3 : σ ≫ i' = i := by rw [Category.assoc, h3, e1]
  have : Mono σ := mono_of_mono_fac e3
  obtain ⟨τ, hτ⟩ := exists_inv σ hr
  have e4 : i' = τ ≫ i := by rw [← e3, ← Category.assoc, hτ, Category.id_comp]
  have e5 : i ≫ q = 1 := hpb.w
  rw [← e2, ← h3, e4]
  simp only [Category.assoc, e5, MonObj.comp_one]
end GlobalTheory.SS.MaxTorus
