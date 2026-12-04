-- Prove2me | Theorems.hex_37.hex_34.Thm_GlobalTheory_DepthSum_thetaCore_trait
-- name    : GlobalTheory.DepthSum.thetaCore_trait
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:05:07.31328+00:00
-- url     : https://prove2.me/theorems/37346bc0-179e-5cb0-a3df-093d7d3d0515
-- title:
--   Depth Sum: theta Core trait
-- statement:
--   The Depth Sum construction uses the theta Core trait property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntFrExtension.lean#L24-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntFrExtension.lean#L24-L111

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_a4.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsResidueFactor
import Definitions.hex_6c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFrameExtensionExists
import Definitions.hex_c4.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePointMemClosed
import Definitions.hex_d4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecUnitClosedFibre
import Definitions.hex_29.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationTrivialTorusAbelianLocus
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_92.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntFrExtension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.DepthSum
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace NumberField
  IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj

theorem GlobalTheory.DepthSum.thetaCore_trait :
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli D l)
    (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β),
    ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (yt : Sp V ⟶ Y.X)
      (z : Sp (FractionRing V) ⟶ Xo.XF c), z ≫ Y.j = spMap (algebraMap V (FractionRing V)) ≫ yt →
      ∀ (G : SAB H (Sp V)) (_m : SABMap G Y.t yt) (t' : SAB H (Sp (FractionRing V)))
        (m2 : SABMap t' G (spMap (algebraMap V (FractionRing V)))),
        ∃ θ : LB.Sec G.PP.L, (∀ σ : LB.Sec G.PP.L, ∃! a : V, ∀ i, σ.f i = constFn G.G.hom _ a * θ.f i) ∧
          (∃ (g : G.G.left) (i : G.PP.L.ι), G.G.hom g = closedPoint V ∧ g ∈ G.G.left.basicOpen (θ.f i)) ∧
          ∃ (w2 : LB.Iso t'.PP.L (G.PP.L.pull m2.φ)) (σ' : LB.Sec t'.PP.L), IsRigIso m2.cm t'.PP G.PP w2 ∧
            (∀ (j : G.PP.L.ι) (k : t'.PP.L.ι) (W : t'.G.left.Opens) (h₁ : W ≤ m2.φ ⁻¹ᵁ G.PP.L.U j)
              (h₂ : W ≤ (G.PP.L.pull m2.φ).U (fun _ => j) ⊓ t'.PP.L.U k),
              (m2.φ.appLE _ _ h₁).hom (θ.f j) =
                resG _ h₂ (w2.s (fun _ => j, k)).val * resG _ (h₂.trans inf_le_right) (σ'.f k)) ∧
            ∀ s' : LB.Sec t'.PP.L, ∃! a : FractionRing V, ∀ i, s'.f i = constFn t'.G.hom _ a * σ'.f i := by sorry
