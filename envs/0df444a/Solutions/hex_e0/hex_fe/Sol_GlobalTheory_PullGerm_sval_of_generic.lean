-- Prove2me | solution 1 for GlobalTheory.PullGerm.sval_of_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:26:41.227169+00:00
-- url     : https://prove2.me/submissions/25bf43ec-87cd-4dbe-99fc-4035c896a0b6

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_65.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Jets_SurjectiveAppTopSqCube
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThreePointSeriesExponentialOfDefect
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StalkMapInjectiveOfFlat
import Definitions.hex_05.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecLinIffComb
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SurjectiveAppTop
import Theorems.hex_43.hex_27.Thm_GlobalTheory_PullGerm_sec_ext_of_inj
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_PullGerm_endK_gK
import Theorems.hex_05.hex_59.Thm_GlobalTheory_ExpInt_gs_scal
import Theorems.hex_1f.hex_16.Thm_GlobalTheory_FrameGeo_powGen_isGen
import Theorems.hex_8a.hex_66.Thm_GlobalTheory_FrameGeo_val_powGen
import Theorems.hex_6c.hex_c7.Thm_GlobalTheory_FunDescent_app_injective
import Theorems.hex_9b.hex_c9.Thm_GlobalTheory_GenericCross_gs_scal
import Theorems.hex_17.hex_8d.Thm_GlobalTheory_PullExpField_sval_secScale
import Theorems.hex_c2.hex_34.Thm_GlobalTheory_PullIntegral_sec_ext_of_inj
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_ad.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_powGen_isGen
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_6f.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_pullMulSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open GlobalTheory GlobalTheory.FamGerm
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PullGerm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt FB ev pt)
open GlobalTheory.FieldBaseChange (constVal gs_scal)
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G]
omit [IsDiscreteValuationRing V] [GrpObj G] [IsCommMonObj G]
namespace GlobalTheory.PullGerm
theorem _root_.solution [Flat G.hom] {L : LB G.left} (hL : L.IsLB) (f : G ⟶ G) (N k : ℕ)
    (mu : LB.Gen (LB.LinComb L (K := Fin 2) ![𝟙 G.left, f.left] ![(N : ℤ), -1])) (hmu : mu.IsGen)
    (σ : H0 L k) (σ' : H0 L (k * N)) (t : V)
    (H : ∀ (Z : Scheme.{0}) (r : Z ⟶ pullback G.hom (jK V)) (z : Z) (J), Good L z J →
      sval σ' (r ≫ gK) z J = constVal (r ≫ pullback.snd G.hom (jK V) ≫ jK V) z t *
        (sval σ ((r ≫ endK f) ≫ gK) z J * (val mu (r ≫ gK) z J ^ k).val))
    (Z : Scheme.{0}) (r : Z ⟶ G.left) (z : Z) (J) (hJ : Good L z J) :
    sval σ' r z J = constVal (r ≫ G.hom) z t * (sval σ (r ≫ f.left) z J * (val mu r z J).val ^ k) := by
  have hk := FrameGeo.powGen_isGen _ _ _ _ hmu k
  obtain ⟨τ, hτ⟩ := exists_sec hL (φ' := fun _ : Fin 1 => 𝟙 G.left) (ε' := fun _ => ((k * N : ℕ) : ℤ))
    (fun W _ g => by
      simp only [Fintype.prod_sum_type, Fin.prod_univ_two, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
        Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, _root_.mul_one, zpow_neg,
        Category.comp_id, Nat.cast_mul]
      rw [mul_left_comm, mul_inv_cancel, _root_.mul_one])
    (pullMulSec σ f.left _ hk)
  have v : ∀ (Z : Scheme.{0}) (r : Z ⟶ G.left) (z : Z) (J), Good L z J →
      sval (SecOps.secScale (scal G.hom t) τ) r z J =
        constVal (r ≫ G.hom) z t * (sval σ (r ≫ f.left) z J * (val mu r z J).val ^ k) := fun Z r z J hJ => by
    rw [PullExpField.sval_secScale _ _ _ _ hJ, gs_scal, hτ Z r z J hJ, sval_pullMulSec _ _ _ hk r z hJ,
      FrameGeo.val_powGen, Units.val_pow_eq_pow_val]
  have : IsDominant (jK V) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
    (((RingHom.injective_iff_ker_eq_bot _).1 (IsFractionRing.injective V (FractionRing V))).le.trans bot_le)⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant (jK V)
  have e := sec_ext_of_inj hL (s := σ') (s' := SecOps.secScale (scal G.hom t) τ)
    (h := (gK : pullback G.hom (jK V) ⟶ G.left)) (fun W => (pullback.fst G.hom (jK V)).app_injective W)
    (fun y J hJ => by
      rw [H _ _ y J hJ, v _ _ y J hJ, Units.val_pow_eq_pow_val]
      simp only [Category.assoc, endK_gK, pullback.condition])
  exact (congrArg (gs r z _) (e _)).trans (v Z r z J hJ)
end GlobalTheory.PullGerm
