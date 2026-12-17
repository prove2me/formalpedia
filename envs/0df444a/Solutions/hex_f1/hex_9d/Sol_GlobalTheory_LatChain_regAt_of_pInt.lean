-- Prove2me | solution 1 for GlobalTheory.LatChain.regAt_of_pInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:39:35.1423+00:00
-- url     : https://prove2.me/submissions/3f59485f-2ae9-40d5-92b5-3a7e930618d2

import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_8e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PIntegralRegularOnCover
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_17.hex_4b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_StandardFourierShortSpan_StdFourier_unit
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
open GlobalTheory GlobalTheory.LatChain
namespace GlobalTheory.LatChain
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y) (p : ℕ), p.Prime → ∀ (f : V.X.functionField), PInt p f → ∀ x : V.X, Ov p x → RegAt x f := by
  intro F _ _ Y V p _ f hf x hx
  obtain ⟨r, hr, hint⟩ := hf
  haveI := GlobalTheory.IsNormalScheme.of_pred V.normal
  have h1 : IsIntegral (V.X.presheaf.stalk x) ((r : V.X.functionField) * f) := hint.tower_top
  obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V.X.presheaf.stalk x)).1 h1
  have hu : IsUnit (r : V.X.presheaf.stalk x) := by
    have hb := Nat.gcd_eq_gcd_ab r p
    rw [hr.gcd_eq_one] at hb
    have hb' : ((r : ℤ) * Nat.gcdA r p : V.X.presheaf.stalk x) + ((p : ℤ) * Nat.gcdB r p : V.X.presheaf.stalk x) = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → V.X.presheaf.stalk x) hb.symm
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one hb' with h | h
    · push_cast at h
      exact isUnit_of_mul_isUnit_left h
    · push_cast at h
      exact absurd (isUnit_of_mul_isUnit_left h) hx
  refine ⟨(hu.unit⁻¹ : (V.X.presheaf.stalk x)ˣ) * a, ?_⟩
  rw [map_mul, ha, ← mul_assoc]
  have : algebraMap (V.X.presheaf.stalk x) V.X.functionField (hu.unit⁻¹ : (V.X.presheaf.stalk x)ˣ) * (r : V.X.functionField) = 1 := by
    have e : ((hu.unit⁻¹ : (V.X.presheaf.stalk x)ˣ) : V.X.presheaf.stalk x) * (r : V.X.presheaf.stalk x) = 1 := hu.val_inv_mul
    rw [← map_natCast (algebraMap (V.X.presheaf.stalk x) V.X.functionField) r, ← map_mul, e, map_one]
  rw [this, one_mul]
end GlobalTheory.LatChain
