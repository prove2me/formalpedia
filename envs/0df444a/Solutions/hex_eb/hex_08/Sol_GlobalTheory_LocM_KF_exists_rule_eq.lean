-- Prove2me | solution 1 for GlobalTheory.LocM.KF.exists_rule_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T14:48:40.247815+00:00
-- url     : https://prove2.me/submissions/bba1d682-cd1a-4224-bc0f-53e36d222755

import Mathlib
import Definitions.hex_94.hex_62.Def_Formalism_LocalToGlobal_LatticeGeometry_AmpleOnAbelianBase
import Definitions.hex_1b.hex_02.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_SameObj
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRootOfKeyFormula
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRuleOneOfKeyFormula
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Definitions.hex_76.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInNormalFormAndArchimedeanConstant
import Definitions.hex_ca.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ChiGen
import Definitions.hex_e2.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInNormalAt
import Definitions.hex_6b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBPair
import Definitions.hex_c3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRescale
import Definitions.hex_9c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyDataDescendCountableSubrings
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueIndependentNormalForm
import Definitions.hex_5b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaKeyRuleValuationUnitOfFunctorial
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_FamUnit
import Definitions.hex_84.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_FamHomogOfHomog
import Definitions.hex_dc.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaKeyRuleValuationUnitOfFunctorialStatement
import Definitions.hex_17.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KeyFormulaPowAndDegree
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NonemptyRingHomComplex
import Definitions.hex_ef.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TorusAlgebraicHolds
import Definitions.hex_46.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KeyFormulaAndKeyCore
import Definitions.hex_c9.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaSqMulSqrtEtaSq
import Theorems.hex_4e.hex_73.Thm_GlobalTheory_LocM_NgC_exists_frame
import Theorems.hex_36.hex_29.Thm_GlobalTheory_LocM_KF_rule_unique
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_6d.hex_6f.Thm_GlobalTheory_DescentPairing_exists_frame
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_06.hex_62.Thm_GlobalTheory_KeyRuleUnique_rule_unique
import Theorems.hex_7b.hex_c2.Thm_GlobalTheory_PowUnif_exists_frame
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_75.hex_07.Thm_GlobalTheory_VeryAmplePow_exists_frame
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.KeyPow GlobalTheory.KeyCl
noncomputable section
open GlobalTheory GlobalTheory.LocM
open GlobalTheory.LocM.KF
variable {g c : ℕ} (kf : KF g c)
namespace GlobalTheory.LocM.KF
theorem _root_.solution (hg : 1 ≤ g)
    (H : ∀ (z : NgC g) (x x' : KeyIn ℂ), z.Frame x → z.Frame x' → KeyPB x' x (RingHom.id ℂ))
    {κ : Rule} (h : IsKF g c κ) : ∃ kf : KF g c, kf.rule = κ := by
  choose x hx using fun z : NgC g => z.exists_frame hg
  have hv : ∀ (z : NgC g) (y : KeyIn ℂ), z.Frame y → κ ℂ y = ((κ ℂ (x z))⁻¹)⁻¹ := fun z y hy => by
    rw [inv_inv]
    exact Units.ext (h.funct ℂ ℂ _ _ _ (H z _ _ (hx z) hy))
  exact ⟨⟨fun z => (κ ℂ (x z))⁻¹, ⟨κ, h, hv⟩, fun h0 => by omega⟩, (rule_unique _ h hv).symm⟩
end GlobalTheory.LocM.KF
