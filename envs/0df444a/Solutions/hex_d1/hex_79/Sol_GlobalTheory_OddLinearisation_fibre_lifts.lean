-- Prove2me | solution 1 for GlobalTheory.OddLinearisation.fibre_lifts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:08:15.204624+00:00
-- url     : https://prove2.me/submissions/b67cf2a3-d479-4b53-89d4-1e51ae255858

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_bd.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbPowDescendsOfIsotropic
import Definitions.hex_30.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SeesawRigidifiedLineBundleDenseFibresStatement
import Definitions.hex_c1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymAndLinearisationOdd
import Theorems.hex_d3.hex_dc.Thm_GlobalTheory_OddLinearisation_exists_canonical_lifts
import Theorems.hex_8f.hex_14.Thm_GlobalTheory_OddLinearisation_exists_transl_lift
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_fe.hex_83.Thm_GlobalTheory_CommutatorPairing_exists_ratio
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_64.hex_0e.Thm_GlobalTheory_SymLiftOdd_exists_ratio
import Theorems.hex_8d.hex_97.Thm_GlobalTheory_ThetaSplit_transl_mul
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.OddLinearisation
open KerPow ThetaSplit
variable {S S' : Scheme.{0}} {A : Over S} [GrpObj A] {M : LB A.left} {x : S' ⟶ S}
namespace GlobalTheory.OddLinearisation
theorem _root_.solution [IsCommMonObj A] [IsLocallyNoetherian S'] (hG : Out.GlobalFnsSt) (hm : Out.MulPullSt)
    (hM : M.IsLB) (P : Out.PolAV S') {φ : P.A.left ⟶ A.left} (hp : IsGrpPullback P.A A x φ) {m : ℕ}
    (hw : LBIso (lbPow P.L (m ^ 2)) (M.pull φ)) :
    (∀ h : 𝟙_ (Over S) ⟶ A, h ^ m = 1 → HasGen M (K := Fin 2) (fun k => φ ≫ ![𝟙 _, transl h] k) ![1, -1]) ∧
    ∀ h h' : 𝟙_ (Over S) ⟶ A, h ^ m = 1 → h' ^ m = 1 →
      ∀ (f : LB.Gen (LB.LinComb M (K := Fin 2) ![𝟙 _, transl h] ![1, -1]))
        (f' : LB.Gen (LB.LinComb M (K := Fin 2) ![𝟙 _, transl h'] ![1, -1])), f.IsGen → f'.IsGen →
        ∀ (Z : Scheme.{0}) (r : Z ⟶ P.A.left) (z : Z) (J), Good M z J →
          val f (r ≫ φ) z J * val f' ((r ≫ φ) ≫ transl h) z J =
            val f' (r ≫ φ) z J * val f ((r ≫ φ) ≫ transl h') z J := by
  obtain ⟨α, hα⟩ := hm S' P m
  obtain ⟨B, hB⟩ := exists_canonical_lifts P.isLB hM hw (by push_cast; rfl) α hα
  have eq : ∀ {h : 𝟙_ (Over S) ⟶ A} {t : P.A.left ⟶ P.A.left}, t ≫ φ = φ ≫ transl h → ∀ k : Fin 2,
      ![𝟙 _, t] k ≫ φ = φ ≫ ![𝟙 _, transl h] k := fun e k => by
    fin_cases k
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact e
  constructor
  · intro h hh
    obtain ⟨t, e, -, ht⟩ := exists_transl_lift hp hh
    obtain ⟨g, hg, -⟩ := hB t ht
    exact HasGen.pull ⟨g, hg⟩ (𝟙 _) fun k => (Category.id_comp _).trans (eq e k)
  · have key : ∀ h : 𝟙_ (Over S) ⟶ A, h ^ m = 1 →
        ∀ f : LB.Gen (LB.LinComb M (K := Fin 2) ![𝟙 _, transl h] ![1, -1]), f.IsGen →
        ∃ (t : P.A.left ⟶ P.A.left) (c : Γ(S', ⊤)ˣ), t ≫ φ = φ ≫ transl h ∧ t ≫ P.A.hom = P.A.hom ∧
          ∀ (Z : Scheme.{0}) (r : Z ⟶ P.A.left) (z : Z) (J), Good M z J →
            val f (r ≫ φ) z J = B Z z J r * (B Z z J (r ≫ t))⁻¹ * gm (r ≫ P.A.hom) z ⊤ c := fun h hh f hf => by
      obtain ⟨t, e, e', ht⟩ := exists_transl_lift hp hh
      obtain ⟨g, hg, vg⟩ := hB t ht
      obtain ⟨c, hc⟩ := CommutatorPairing.exists_ratio hM
        (fun U _ q => Finset.prod_congr rfl fun k _ => congrArg (fun s => q s ^ _) (eq e k).symm)
        P.A.hom η[P.A].left (Over.w _) (hG _ _ P.isAb).2 (DVR.pullGen_isGen _ _ _ _ hf φ) hg
      exact ⟨t, c, e, e', fun Z r z J hJ => by rw [← vg Z r z J hJ, ← hc Z r z J hJ, val_pull hJ]⟩
    intro h h' hh hh' f f' hf hf' Z r z J hJ
    obtain ⟨t, c, e₁, e₂, v⟩ := key h hh f hf
    obtain ⟨t', c', e₁', e₂', v'⟩ := key h' hh' f' hf'
    have tt : t ≫ t' = t' ≫ t := hp.1.hom_ext (by
      rw [Category.assoc, Category.assoc, e₁, e₁', ← Category.assoc, ← Category.assoc, e₁, e₁', Category.assoc,
        Category.assoc, ← transl_mul, ← transl_mul, mul_comm]) (by
      rw [Category.assoc, Category.assoc, e₂, e₂', e₂])
    rw [Category.assoc r φ, Category.assoc r φ, ← e₁, ← e₁', ← Category.assoc, ← Category.assoc, v _ _ z J hJ,
      v _ _ z J hJ, v' _ _ z J hJ, v' _ _ z J hJ]
    simp only [Category.assoc, e₂, e₂', tt]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
end GlobalTheory.OddLinearisation
