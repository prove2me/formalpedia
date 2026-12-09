-- Prove2me | Theorems.hex_48.hex_7c.Thm_GlobalTheory_TorRef_value_eq
-- name    : GlobalTheory.TorRef.value_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T07:18:49.658091+00:00
-- url     : https://prove2.me/theorems/487c0964-e3e4-5952-8ed0-dd4a074c94d4
-- title:
--   Tor Ref: value eq
-- statement:
--   The Tor Ref construction uses the value eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFrameOfFreeSec.lean#L175-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFrameOfFreeSec.lean#L175-L274

import Mathlib
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_92.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcGenericPointExtendsPowerSeries
import Definitions.hex_b1.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionFramesMoveToCoverAndRingExtension
import Definitions.hex_cc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenOfFrames
import Definitions.hex_74.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericSectionExtendsNormal
import Definitions.hex_fb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecMapFromSpecOfRangeSubset
import Definitions.hex_95.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SemiAbelianModelDeterminedByGenericFibre
import Definitions.hex_07.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PulledSectionsFormBasisIdOfPulledSectionsFormBas
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_13.hex_47.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsoUniqueOfRig
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_2b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrameOfFreeSec
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam
open scoped CategoryTheory.Obj Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorRef
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
open GlobalTheory.FramePull GlobalTheory.ConstFam

theorem GlobalTheory.TorRef.value_eq (hG : GlobalFnsSt) {R W : Type} [CommRing R] [IsDomain R] [CommRing W] [IsDomain W] {Z : Scheme.{0}}
    {t : SAB H (Sp R)} {tC : SAB H Z} {u : SAB H (Sp (FractionRing R))} {x : Sp (FractionRing R) ⟶ Z}
    {Dd : SAB H (Sp (FractionRing W))} {tW : SAB H (Sp W)} {φ : R →+* W} {gam : FractionRing R →+* FractionRing W}
    {χ : Sp W ⟶ Z} (h : spMap gam ≫ x = jK W ≫ χ) (hsq : spMap gam ≫ jK R = jK W ≫ spMap φ)
    (hD : IsProper Dd.G.hom) {aT : SABMap u t (jK R)} {aC : SABMap u tC x} {c0 : SABMap Dd u (spMap gam)}
    {mm : SABMap Dd tW (jK W)} {a1 : SABMap tW t (spMap φ)} {a3 : SABMap tW tC χ}
    (e₁ : c0.φ ≫ aT.φ = mm.φ ≫ a1.φ) (e₂ : c0.φ ≫ aC.φ = mm.φ ≫ a3.φ) {wT wC w0 wm w1 w3}
    (rT : RW aT wT) (rC : RW aC wC) (r0 : RW c0 w0) (rm : RW mm wm) (r1 : RW a1 w1) (r3 : RW a3 w3) {N : ℕ}
    {ΦR : (Over.mk (𝟙 (Sp (FractionRing R))) ⊗ u.G).left ⟶ (Over.mk (𝟙 (Sp R)) ⊗ t.G).left}
    {Φx : (Over.mk (𝟙 (Sp (FractionRing R))) ⊗ u.G).left ⟶ (Over.mk x ⊗ tC.G).left}
    {Φ1 : (Over.mk (𝟙 (Sp W)) ⊗ tW.G).left ⟶ (Over.mk (𝟙 (Sp R)) ⊗ t.G).left}
    {Φ3 : (Over.mk (𝟙 (Sp W)) ⊗ tW.G).left ⟶ (Over.mk χ ⊗ tC.G).left}
    (a₁ : ΦR ≫ (fst (Over.mk (𝟙 (Sp R))) t.G).left = (fst (Over.mk (𝟙 (Sp (FractionRing R)))) u.G).left ≫ jK R)
    (a₂ : ΦR ≫ (snd (Over.mk (𝟙 (Sp R))) t.G).left = (snd (Over.mk (𝟙 (Sp (FractionRing R)))) u.G).left ≫ aT.φ)
    (x₁ : Φx ≫ (fst (Over.mk x) tC.G).left = (fst (Over.mk (𝟙 (Sp (FractionRing R)))) u.G).left ≫ 𝟙 _)
    (x₂ : Φx ≫ (snd (Over.mk x) tC.G).left = (snd (Over.mk (𝟙 (Sp (FractionRing R)))) u.G).left ≫ aC.φ)
    (p₁ : Φ1 ≫ (fst (Over.mk (𝟙 (Sp R))) t.G).left = (fst (Over.mk (𝟙 (Sp W))) tW.G).left ≫ spMap φ)
    (p₂ : Φ1 ≫ (snd (Over.mk (𝟙 (Sp R))) t.G).left = (snd (Over.mk (𝟙 (Sp W))) tW.G).left ≫ a1.φ)
    (s₁ : Φ3 ≫ (fst (Over.mk χ) tC.G).left = (fst (Over.mk (𝟙 (Sp W))) tW.G).left ≫ 𝟙 _)
    (s₂ : Φ3 ≫ (snd (Over.mk χ) tC.G).left = (snd (Over.mk (𝟙 (Sp W))) tW.G).left ≫ a3.φ)
    {a : LB.Sec (LPow u.G u.PP.L (N : ℤ) (Over.mk (𝟙 _)))} {b : LB.Sec (LPow t.G t.PP.L (N : ℤ) (Over.mk (𝟙 _)))}
    {c : LB.Sec (LPow tW.G tW.PP.L (N : ℤ) (Over.mk (𝟙 _)))} {f : LB.Sec (LPow tC.G tC.PP.L (N : ℤ) (Over.mk x))}
    {b' : LB.Sec (LPow tC.G tC.PP.L (N : ℤ) (Over.mk χ))} (hA : TransportedAlt wT ΦR a b) (hf : TransportedAlt wC Φx a f) (hc : TransportedAlt w1 Φ1 c b)
    (hb' : TransportedAlt w3 Φ3 c b') {Y : Scheme.{0}} (r : Y ⟶ (Over.mk (jK W ≫ χ) ⊗ tC.G).left) (z : Y) {J}
    (hJ : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Good tC.PP.L z J) :
    FramePull.sv f (r ≫ ((Over.homMk (spMap gam) h : Over.mk (jK W ≫ χ) ⟶ Over.mk x) ▷ tC.G).left) z J =
      FramePull.sv b' (r ≫ ((Over.homMk (jK W) rfl : Over.mk (jK W ≫ χ) ⟶ Over.mk χ) ▷ tC.G).left) z J := by sorry
