-- Prove2me | Theorems.hex_3d.hex_8b.Thm_GlobalTheory_FlatCM_HomLat_LieSpan_smul_diff_eq
-- name    : GlobalTheory.FlatCM.HomLat.LieSpan.smul_diff_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:07:26.014647+00:00
-- url     : https://prove2.me/theorems/3d8b8afe-59ec-5589-b7f3-62e747beb17e
-- title:
--   Lie Span: smul diff eq
-- statement:
--   The Lie Span construction uses the smul diff eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieEigenLatticeLeSpanCmHomImages.lean#L122-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieEigenLatticeLeSpanCmHomImages.lean#L122-L156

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {K : Type} [Field K] [NumberField K]
  {A B : PAT H (Sp (𝓞 K))} {FA : GenFib A.pol} {FB : GenFib B.pol}
open IntCoord

theorem GlobalTheory.FlatCM.HomLat.LieSpan.smul_diff_eq {p : ℕ} {φ : Fin p → (A.t.G ⟶ B.t.G)}
    {MP : Fin p → ((Fin FA.P₀.g → K) →ₗ[K] (Fin FB.P₀.g → K))} (hMP : ∀ a, FA.IsDiffOf FB (φ a) (MP a))
    {f : A.t.G ⟶ B.t.G} {M : (Fin FA.P₀.g → K) →ₗ[K] (Fin FB.P₀.g → K)} (hM : FA.IsDiffOf FB f M) {n : ℕ}
    {x : Fin p → 𝓞 E} (hfn : f ^ n = ∏ a, (A.t.act.act (x a) ≫ φ a)) {τ : 𝓞 E →+* 𝓞 K} {e : Fin FA.P₀.g → K}
    (he : e ∈ FA.eigLat A.t.act τ) : n • M e = ∑ a, ((τ (x a) : 𝓞 K) : K) • MP a e := by sorry
