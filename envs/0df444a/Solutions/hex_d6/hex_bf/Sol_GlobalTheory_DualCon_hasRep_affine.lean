-- Prove2me | solution 1 for GlobalTheory.DualCon.hasRep_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T22:24:16.262281+00:00
-- url     : https://prove2.me/submissions/7cafa26f-9bfd-4534-9a61-8819ef396b14

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescendsToFinitelyGeneratedSubring
import Definitions.hex_0c.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasProperSmoothDualRepresentativeFiniteTypeStatement
import Definitions.hex_06.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeBisStatement
import Definitions.hex_0a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasProperSmoothDualRepresentativeGrpPullbackIffStatement
import Definitions.hex_81.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDualRepresentableAffineBase
import Theorems.hex_e0.hex_a3.Thm_GlobalTheory_AbelianLimit_abelianScheme_descends_to_fg_subring
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_7d.hex_a4.Thm_GlobalTheory_T_baseChangeBis
import Theorems.hex_2f.hex_cc.Thm_GlobalTheory_T_hasProperSmoothDualRepresentative_finiteType
import Theorems.hex_08.hex_07.Thm_GlobalTheory_T_hasProperSmoothDualRepresentative_grpPullback_iff
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DualCon
namespace GlobalTheory.DualCon
theorem _root_.solution : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A →
    SmoothOfRelativeDimension g A.hom → HasRep A g (𝟙_ _) := by
  intro R _ A _ g hA hg
  obtain ⟨S, B, _, φ, -, hS, hB, hgB, hφ⟩ :=
    GlobalTheory.AbelianLimit.abelianScheme_descends_to_fg_subring R g A ∅ hA hg
  have h₀ : HasRep B g (𝟙_ _) := GlobalTheory.T.hasProperSmoothDualRepresentative_finiteType S B g hB hgB
  exact (GlobalTheory.T.hasProperSmoothDualRepresentative_grpPullback_iff _ _ _ B A φ hφ g (𝟙_ _)).1.2 (GlobalTheory.T.baseChangeBis _ B _ _ g (toUnit _) h₀)
end GlobalTheory.DualCon
