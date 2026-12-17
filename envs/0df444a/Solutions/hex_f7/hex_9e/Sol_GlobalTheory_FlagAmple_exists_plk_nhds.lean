-- Prove2me | solution 1 for GlobalTheory.FlagAmple.exists_plk_nhds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:20:27.146732+00:00
-- url     : https://prove2.me/submissions/740f09ec-90c5-4894-ad33-6ece5f4df763

import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_f6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetDivZero
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_fa.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineStableLieEigenspaceFrame
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TriIff
import Definitions.hex_93.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProperFlagOverAffineStatement
import Definitions.hex_f3.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagDetDivisorTrivialStableStatement
import Definitions.hex_3e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagSectionsStableStatement
import Definitions.hex_d3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProperAffineFlagSections
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_3f.hex_4d.Thm_GlobalTheory_ShFam_EigSpread_exists_stable_eigFrame
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_47.hex_74.Thm_GlobalTheory_T_exists_flag_sections_stable
import Theorems.hex_1b.hex_8b.Thm_GlobalTheory_T_flag_det_divisor_trivial_stable
import Theorems.hex_12.hex_58.Thm_GlobalTheory_T_isProper_flag_over_affine
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
noncomputable section
open GlobalTheory GlobalTheory.FlagAmple
namespace GlobalTheory.FlagAmple
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (k : s.Comp) (z : gen s.T.Z), ∃ (V : (gen s.T.Z).Opens) (f : ((Φ.C k).π ⁻¹ᵁ V).toScheme ⟶ Sp Γ(gen s.T.Z, V)), z ∈ V ∧ IsAffineOpen V ∧ IsProper f ∧ (∀ τ : D.host.E →+* ℂ, GlobalTheory.CechPic.pull ((Φ.C k).π ⁻¹ᵁ V).ι (toPic (GlobalTheory.FlagAmple.detDiv (Φ.C k) τ (S.Dw.mult τ))) = 0) ∧ ∃ (M : GlobalTheory.FlagAmple.Step S.Dw → ℕ) (t : ∀ x : GlobalTheory.FlagAmple.Step S.Dw, Fin (M x + 1) → (((Φ.C k).Y.lb (-GlobalTheory.FlagAmple.detDiv (Φ.C k) x.1 (x.2.1 : ℕ))).pull ((Φ.C k).π ⁻¹ᵁ V).ι).Sec) (ht : ∀ x, ⨆ m, nonzeroLocus (t x m) = ⊤), ∀ (K : Type) [Field K] [IsAlgClosed K] (a a' : Sp K ⟶ ((Φ.C k).π ⁻¹ᵁ V).toScheme), a ≫ f = a' ≫ f → (∀ x, a ≫ GlobalTheory.ProjSpace.toProj f (t x) (ht x) = a' ≫ GlobalTheory.ProjSpace.toProj f (t x) (ht x)) → a = a' := by
  intro D A N j S κ s Φ k z
  obtain ⟨V, hV, φ, g, hz, hstr, hst⟩ := GlobalTheory.ShFam.EigSpread.exists_stable_eigFrame _ _ _ _ _ _ _ _ s.T.Z z
  have h1 := GlobalTheory.T.flag_det_divisor_trivial_stable D A N j S κ s Φ k V hV φ g hstr hst
  have hP := GlobalTheory.T.isProper_flag_over_affine D A N j S κ s Φ k V hV
  have h23 := GlobalTheory.T.exists_flag_sections_stable D A N j S κ s Φ k V hV φ g hstr hst
  refine ⟨V, ((Φ.C k).π ∣_ V) ≫ hV.isoSpec.hom, hz, hV, ?_, ?_, ?_⟩
  · exact hP
  · exact h1
  · exact h23
end GlobalTheory.FlagAmple
