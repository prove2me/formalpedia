-- Prove2me | solution 1 for GlobalTheory.TraitRank.order_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:23:50.699599+00:00
-- url     : https://prove2.me/submissions/9bc17cf0-4c37-48f2-9022-07d0ff00cb8e

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_f8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedEtaleCompletion
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Definitions.hex_92.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupDivisorAmpleCriterion
import Theorems.hex_7b.hex_bf.Thm_P2M_GlobalTheory_TraitRank_evalZ_comb__db3d3fc41bde
import Theorems.hex_62.hex_12.Thm_GlobalTheory_TraitRank_finrank_le_min_of_range
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_75.hex_95.Thm_GlobalTheory_Forms_projective_of_int
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_56.hex_6b.Thm_GlobalTheory_PolFan_IsPolFanOn_exists_nat
import Theorems.hex_be.hex_ee.Thm_GlobalTheory_PolFan_balForms_eq_levelForms
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_66.hex_87.Thm_GlobalTheory_Toroidal_IsMonomial_nonneg
import Theorems.hex_a7.hex_1e.Thm_GlobalTheory_VB_IsMaxSubDeg_nonneg
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.TraitRank
namespace GlobalTheory.TraitRank
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (X Z : GMod Xo c) (Y : Model Xo c (RingHom.id c.F)) (BY : EffCartierData Y.X) (π : Z.X ⟶ X.X) (e : gen Y ≅ gen Z) (J : X.X.IdealSheafData) (EX : EffCartierData Z.X) (n d d' k g : ℕ) (φs : InvFun ℤ) (𝒩 : Finset ℕ) (φ : InvFun (𝓞 E)) (DX : EffCartierData X.X), Module.finrank ℚ E * min D.p D.q ≤ g → IsPolFan id g φs → Refines H (min D.p D.q) φs 𝒩 φ → HasCones (ConeZ E φs) X → X.N4 → IsPol (comb d (resInt _ φs) 0 φ) k X DX → 0 < d' → IsPhiDiv (comb 0 φ d' φ) Y BY → IsBlowOf X Z Y BY π e J EX n → ∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W], CDvr W → ¬ (∀ p : ℕ, p.Prime → IsUnit (p : W)) → ∀ ϖ : W, Irreducible ϖ → ∀ (χ : Sp W ⟶ Z.X) (t : SAB H (Sp W)) (_ : SABMap t Z.t χ) (P : PELUnif (maximalIdeal W) t), Set.range (jK W ≫ χ) ⊆ Set.range Z.j → ∀ be ∈ levelForms H 1 P.D.toPre.X, IsMonomial P.D.toPre ![ϖ] ![be] → ∃ m : ℕ, (m : ℝ) = (comb 0 φ (n * d') φ).evalZ be := by
  intro E _ _ _ H D l Xo c X Z Y BY π e J EX n d d' k g φs 𝒩 φ DX _ _ href _ _ _ _ _ _ W _ _ _ hW _ ϖ _ χ t mt P hχ be
    hbe hmon
  obtain ⟨hdvr, -, hch⟩ := hW
  haveI := hdvr
  haveI := hch
  have hrk := finrank_le_min_of_range Z W χ t mt P hχ
  haveI : Module.Projective (𝓞 E) P.D.toPre.X := GlobalTheory.Forms.projective_of_int (𝓞 E) P.D.toPre.X
  have hF := href.1 P.D.toPre.X hrk
  have hbal : be ∈ balForms H.bar P.D.toPre.X := by rw [balForms_eq_levelForms]; exact hbe
  obtain ⟨a, ha⟩ := hF.exists_nat hbal (fun y => hmon.nonneg 0 y)
  refine ⟨n * d' * a, ?_⟩
  rw [evalZ_comb', ha]
  push_cast
  ring
end GlobalTheory.TraitRank
