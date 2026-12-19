-- Prove2me | solution 1 for GlobalTheory.TorRef.blowOrdSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T15:48:15.924807+00:00
-- url     : https://prove2.me/submissions/c099fa2e-b8ae-48cf-9c59-d86774e3b918

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_78.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorArcBlowupStatement
import Definitions.hex_a3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBlowupCombinedStatement
import Definitions.hex_2c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeConditionsProductStatement
import Definitions.hex_3d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConesOfPhiDivisorStatement
import Definitions.hex_aa.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupOrderHolds
import Theorems.hex_70.hex_6f.Thm_GlobalTheory_TorRef_coneZ_pull_equiv
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_88.hex_1e.Thm_Formalism_L2_FormalSeriesBounds_Cart_Good_comb
import Theorems.hex_c1.hex_ed.Thm_GlobalTheory_FlagTan_IsWedgeVal_comb
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_96.hex_f6.Thm_GlobalTheory_T_cone_conditions_product
import Theorems.hex_93.hex_fa.Thm_GlobalTheory_T_cones_of_phi_divisor
import Theorems.hex_f2.hex_1a.Thm_GlobalTheory_T_phi_divisor_arc_blowup
import Theorems.hex_d4.hex_e2.Thm_GlobalTheory_T_polarization_blowup_combined
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan
open GlobalTheory GlobalTheory.TorRef
namespace GlobalTheory.TorRef
theorem _root_.solution : BlowOrdSt := by
  intro E _ _ _ H D l Xo c X Z Y BY π e J EX n d d' k g φs 𝒩 φ DX hg hfan hR hC hN4 hpol hd' hY hB
  have hA : IsPhiDiv (comb 0 φ (n * d') φ) Z EX := by
    intro W _ _ _ hW ϖ hϖ χ t μ P hχ be hbe hm
    by_cases hp : ∀ p : ℕ, p.Prime → IsUnit (p : W)
    · exact GlobalTheory.T.phi_divisor_arc_blowup E H D l Xo c X Z Y BY π e J EX n d' φ hY hB W hW hp ϖ hϖ χ t μ P hχ be hbe hm
    · exact GlobalTheory.T.polarization_blowup_combined E H D l Xo c X Z Y BY π e J EX n d d' k g φs 𝒩 φ DX hg hfan hR hC hN4 hpol hd' hY hB W hW hp
        ϖ hϖ χ t μ P hχ be hbe hm
  exact ⟨hA, GlobalTheory.T.cones_of_phi_divisor E H D l Xo c Z g φs 𝒩 φ EX (n * d') hg hfan hR
    (GlobalTheory.T.cone_conditions_product E H D l Xo c X Z π (ConeZ E φs) (coneZ_pull_equiv φs) hB.2.1 hB.2.2.1 hC) (Nat.mul_pos hB.1 hd') hA⟩
end GlobalTheory.TorRef
