-- Prove2me | Theorems.hex_25.hex_0e.Thm_GlobalTheory_FlatCM_HomLat_LieSpan_exists_pow_eq
-- name    : GlobalTheory.FlatCM.HomLat.LieSpan.exists_pow_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:07:27.656696+00:00
-- url     : https://prove2.me/theorems/250e66d3-b390-5bae-8056-5248f42016e7
-- title:
--   Lie Span: exists pow eq
-- statement:
--   The Lie Span construction uses the exists pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieEigenLatticeLeSpanCmHomImages.lean#L90-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieEigenLatticeLeSpanCmHomImages.lean#L90-L111

import Mathlib
import Definitions.hex_46.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLinearHomProd
import Definitions.hex_fc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegralTangentVectorCoordinates
import Definitions.hex_a0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueDifferentialMonHomLieBasis
import Definitions.hex_03.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FamilyIdentitiesDescendFieldToDedekind
import Definitions.hex_e5.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmFamilyDescendsToNumberField
import Definitions.hex_02.hex_81.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HasTypeBaseChange
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPullback
import Definitions.hex_d0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRing
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_b2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionPrincipalTriplesTensorLattiStatement
import Definitions.hex_53.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTensorRetractOfCmDatumRankOneStatement
import Definitions.hex_68.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerRelationLinearHomsCmSignatureTypeStatement
import Definitions.hex_57.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqPowOfBaseChangeEqPowPrincipalAbelianCMTripleStatement
import Definitions.hex_ec.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmObjHomOfTypeLinearIndependentStatement
import Definitions.hex_4b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfMemSpanRingOfIntegersMapNumberFieldStatement
import Definitions.hex_8d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenLatticeImageLeSpanAfterBaseChangeStatement
import Definitions.hex_32.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieEigenLatticeLeSpanCmHomImages
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_e5.hex_9f.Thm_GlobalTheory_GoodPoint_exists_pow_eq
import Theorems.hex_7c.hex_93.Thm_GlobalTheory_TorusExt_exists_pow_eq
import Theorems.hex_da.hex_ad.Thm_Reformulated_AutPerF_IsUnitBall_exists_pow_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory GlobalTheory.CM
open scoped CategoryTheory.Obj
set_option autoImplicit false
open GlobalTheory GlobalTheory.FlatCM GlobalTheory.FlatCM.HomLat GlobalTheory.FlatCM.HomLat.LieSpan
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {R R' : Type} [CommRing R] [CommRing R']
  {j : R →+* R'} {A B : PAT H (Sp R)} {A' B' : PAT H (Sp R')} (mA : SABMap A'.t A.t (spMap j))
  (mB : SABMap B'.t B.t (spMap j))

theorem GlobalTheory.FlatCM.HomLat.LieSpan.exists_pow_eq {n : ℕ} {f : A.t.G ⟶ B.t.G} {φ : Fin n → (A.t.G ⟶ B.t.G)}
    (hf : Serre.IsLinearHom A.t.act B.t.act f) (hφ : ∀ a, Serre.IsLinearHom A.t.act B.t.act (φ a)) {x₀ : 𝓞 E}
    (h₀ : x₀ ≠ 0) {x : Fin n → 𝓞 E} (h : (A.t.act.act x₀ ≫ f) * ∏ a, (A.t.act.act (x a) ≫ φ a) = 1) :
    ∃ N : ℕ, 0 < N ∧ ∃ y : Fin n → 𝓞 E, f ^ N = ∏ a, (A.t.act.act (y a) ≫ φ a) := by sorry
