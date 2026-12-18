-- Prove2me | solution 1 for UpperTheory.integral_p_adic_point_labels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T02:02:40.091486+00:00
-- url     : https://prove2.me/submissions/5fd70bc8-2209-4fdf-929b-3c97bae84658

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_7b.hex_33.Def_Development_AutomorphicArithmetic_DivisorFrames_PAdicPointTorsionFrame
import Definitions.hex_50.hex_ef.Def_Development_AutomorphicArithmetic_DivisorFrames_TorsionCharacterIntegralPoint
import Definitions.hex_4e.hex_84.Def_Development_AutomorphicArithmetic_DivisorFrames_PAdicLatticeMembershipApproximated
import Definitions.hex_79.hex_8b.Def_Development_AutomorphicArithmetic_DivisorFrames_IntegralPAdicPointLabels
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_GeoGraft_Keeps_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_eb.hex_37.Thm_GlobalTheory_LocM_At_FlP_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_12.hex_c7.Thm_GlobalTheory_LocM_FJ_DVF_isAdicComplete
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_18.hex_1a.Thm_GlobalTheory_PadicComplexHost_mem_iff_norm
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_9a.hex_b9.Thm_ReciprocityTheory_PGsh_FP_ext
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_08.hex_d0.Thm_UpperTheory_p_adic_lattice_membership_approximated
import Theorems.hex_f9.hex_3a.Thm_UpperTheory_p_adic_point_torsion_frame
import Theorems.hex_c3.hex_dd.Thm_UpperTheory_torsion_character_integral_point


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct Matrix
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Pdiv GlobalTheory.HTLat GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.FlatModel GlobalTheory.RootFrame
open scoped NNReal
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
namespace UpperTheory
theorem _root_.solution :
    GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel.HodgeTateKernelAtPoint → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c (algebraMap (𝓞 c.F) c.F)) [IsLocallyNoetherian Z.X], Z.X.IsSeparated → ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : Sp ↥(intO ℂ_[p]) ⟶ Z.X) (y : Sp ℂ_[p] ⟶ Xo.XF c), 2 ≤ n → spMap (intO ℂ_[p]).subtype ≫ x = y ≫ Z.j → AlgDef (spMap (intO ℂ_[p]).subtype ≫ x) → ∀ ch : Dw.La → TorsChar Z.t x (p ^ n), WeilLab Z (intO ℂ_[p]).subtype x y (p ^ n) ch → ∀ (g : ℕ) (e : Fin g → (Sp (DualNumber ↥(intO ℂ_[p])) ⟶ Z.t.G.left)) (h : Dw.La → Fin g → ↥(intO ℂ_[p])), IsTanBasis Z.t x e → (∀ a, DlogIs Z.t p n (ch a) e (h a)) → ∃ b : (Fin g → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] ⊗[ℤ] Dw.La, PtData Dw p n (fun o i => (h o i : ℂ_[p])) b (latCo Z.t p (spMap (intO ℂ_[p]).subtype ≫ x) (fun i => spMap (dualMap (intO ℂ_[p]).subtype) ≫ e i)) ∧ EigTo Dw Z.t (spMap (intO ℂ_[p]).subtype ≫ x) (fun i => spMap (dualMap (intO ℂ_[p]).subtype) ≫ e i) b := by
  intro HT E _ _ _ H Dw l Xo c Z _ hsep p _ n x y hn hxy halg ch hW g e h he hd
  have key : ∀ O : Subring ℂ_[p], O = (𝓞_ℂ_[p]).toSubring → ∀ (yb : Sp ↥O ⟶ Z.X),
      spMap O.subtype ≫ yb = y ≫ Z.j → AlgDef (spMap O.subtype ≫ yb) →
      ∀ ch : Dw.La → TorsChar Z.t yb (p ^ n), WeilLab Z O.subtype yb y (p ^ n) ch →
      ∀ (e : Fin g → (Sp (DualNumber ↥O) ⟶ Z.t.G.left)), IsTanBasis Z.t yb e →
      ∃ b, HTLin Dw Z.t p n O.subtype yb ch e b := by
    rintro O rfl yb h1 h2 ch h3 e h4
    exact UpperTheory.p_adic_point_torsion_frame HT E H Dw l Xo c Z hsep p n yb y (by omega) h1 h2 ch h3 g e h4
  have hO : intO ℂ_[p] = (𝓞_ℂ_[p]).toSubring := by
    ext z
    exact (GlobalTheory.PadicComplexHost.mem_iff_norm p z).symm
  obtain ⟨b, hb1, hb2, hb3⟩ := key _ hO x hxy halg ch hW e he
  have hc := UpperTheory.torsion_character_integral_point E H Dw l Xo c Z hsep p n x y hn hxy ch hW g e h he hd
  have hb1' : ∀ a i, ‖(h a i : ℂ_[p]) - pr Dw (b (Pi.single i 1)) a‖ ≤ (p : ℝ)⁻¹ ^ n :=
    fun a i => hb1 a (h a) (hd a) i
  exact ⟨b, ⟨hb1', UpperTheory.p_adic_lattice_membership_approximated E H Dw p n g (fun o i => (h o i : ℂ_[p])) b _ hn hb1' (fun cf => (hc cf).1)
    (fun cf => (hc cf).2), fun cf => (hc cf).2, hb3⟩, hb2⟩
end UpperTheory
