-- Prove2me | Theorems.hex_47.hex_01.Thm_GlobalTheory_Poinc_Clocx_congMod_iff
-- name    : GlobalTheory.Poinc.Clocx.congMod_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T03:12:12.725121+00:00
-- url     : https://prove2.me/theorems/47016036-4561-522f-a2fc-cb2a6cc6d802
-- title:
--   Clocx: cong Mod iff
-- statement:
--   The Clocx construction uses the cong Mod iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRankFormMinimalTuplesAtClosedPoint.lean#L52-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRankFormMinimalTuplesAtClosedPoint.lean#L52-L65

import Mathlib
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_80.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelTraitCharacterGroupFinrankLeGenusThree
import Definitions.hex_0a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNoetherianRingStalk
import Definitions.hex_3f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagOfMatRel
import Definitions.hex_93.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndCharExistsOfIsMonHom
import Definitions.hex_99.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EssFiniteTypeIntStalk
import Definitions.hex_06.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatEnd
import Definitions.hex_78.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BetaPos
import Definitions.hex_e2.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSurjectiveDiagonalLatticeMapTraitStatement
import Definitions.hex_34.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMinimalPsiCoordinateAssociatedFourierPowerStatement
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_9d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeeperThetaValueGaloisConjugateExtension
import Definitions.hex_07.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianOfGenericAbelianOfClosedIsGt
import Definitions.hex_30.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_PullGt
import Definitions.hex_51.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRankFormMinimalTuplesAtClosedPoint
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Clocx

theorem GlobalTheory.Poinc.Clocx.congMod_iff {X A B : Type} [AddCommGroup X] (φ : X ≃+ (A → B → ℤ)) (N : ℕ) (y y' : X) :
    CongMod N y y' ↔ ∀ u i, (N : ℤ) ∣ φ y u i - φ y' u i := by sorry
