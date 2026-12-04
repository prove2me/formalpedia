-- Prove2me | Theorems.hex_0f.hex_36.Thm_GlobalTheory_PowerTangent_tmap_constPt
-- name    : GlobalTheory.PowerTangent.tmap_constPt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:22:27.665934+00:00
-- url     : https://prove2.me/theorems/0f360be5-761d-5cae-a38c-36bfed35775e
-- title:
--   Power Tangent: tmap const Pt
-- statement:
--   The Power Tangent construction uses the tmap const Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SiegelFamilyTangentDimensionBound.lean#L288-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SiegelFamilyTangentDimensionBound.lean#L288-L332

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_84.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SharpRelations
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_9a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsKsMatrixStatement
import Definitions.hex_d9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinrankSymmCommutantKroneckerLeStatement
import Definitions.hex_97.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelAbelianSchemeConstOverDualNumbersStatement
import Definitions.hex_c8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelPullbackIdCompCancelStatement
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_12.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelFamilyTangentDimensionBound
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.PowerTangent

theorem GlobalTheory.PowerTangent.tmap_constPt (L1 : Out.Laws) (L2 : Out.Laws2)
    (hT : ∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen)
    {g k : ℕ} {J : Type} {w w' : J} {o : Type} [CommRing o] {b : TBase o k} {K : Type} [Field K] {r : ℕ} {β : o →+* K}
    (t : TObj g k J b (spMap ((algebraMap K (TrivSqZeroExt K (Fin r → K))).comp β))) (ht : t.Prim w w')
    (t₀ : TObj g k J b (spMap β)) (φ₀ : t₀.A.left ⟶ t.A.left)
    (hφ : IsGrpPullback t₀.A t.A (spMap (TrivSqZeroExt.fstHom K K (Fin r → K)).toRingHom) φ₀)
    (hL : LBIso t₀.L (t.L.pull φ₀))
    (hp : ∀ i, (t₀.pt i).left ≫ φ₀ = spMap (TrivSqZeroExt.fstHom K K (Fin r → K)).toRingHom ≫ (t.pt i).left)
    (ha : ∀ j, (t₀.act j).left ≫ φ₀ = φ₀ ≫ (t.act j).left) (lam : (Fin r → K) →ₗ[K] K)
    (H : ∀ (G : Over (Sp (DualNumber K))) [GrpObj G] (ψ : G.left ⟶ t.A.left), IsGrpPullback G t.A (spMap (dirMap lam)) ψ →
      ∃ ψ₀ : G.left ⟶ t₀.A.left, IsGrpPullback G t₀.A (spMap (algebraMap K (DualNumber K))) ψ₀ ∧
        ∀ io : t₀.A.left ⟶ G.left, io ≫ ψ = φ₀ →
          io ≫ G.hom = t₀.A.hom ≫ spMap (TrivSqZeroExt.fstHom K K K).toRingHom → io ≫ ψ₀ = 𝟙 _) :
    ∃ t' : TObj g k J b (spMap ((algebraMap K (DualNumber K)).comp β)),
      TMap t' t (spMap (dirMap lam)) ∧ TMap t' t (constPt (spMap (dirMap lam))) := by sorry
