-- Prove2me | Theorems.hex_1a.hex_bc.Thm_GlobalTheory_CompanionTheory_SmallLift_lift_aux
-- name    : GlobalTheory.CompanionTheory.SmallLift.lift_aux
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T16:18:47.59048+00:00
-- url     : https://prove2.me/theorems/1abc1c77-c956-508a-af09-017799f64ae5
-- title:
--   Small Lift: lift aux
-- statement:
--   The Small Lift construction uses the lift aux property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemOfSmulEqZero.lean#L152-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemOfSmulEqZero.lean#L152-L220

import Mathlib
import Definitions.hex_c7.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_H1DimGeAbelianDim
import Definitions.hex_33.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Pull1RestrictPairRestriction
import Definitions.hex_9f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteTorusExtensionOfModel
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MulLeftCompOfPullbackPointEquivMul
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeAndRelDimOfIsGrpPullback
import Definitions.hex_75.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullbackSecondCohomologyOfEq
import Definitions.hex_1e.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveTorsorClassAdditiveStatement
import Definitions.hex_f9.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemOfSmulEqZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmallLift
open GlobalTheory.CompanionTheory.SysBC
open GlobalTheory.FieldModel
variable {R : Type} [CommRing R] [IsLocalRing R] {t : R}

theorem GlobalTheory.CompanionTheory.SmallLift.lift_aux (hD : DescentSt) (hL : LowSt) (hAx : AxOSt) (hNP : NoPrimSt)
    (A : Over (Sp R)) [GrpObj A] (g : ℕ) (hA : IsAbelianScheme A)
    [A.left.IsSeparated] (ht : ∀ x, ¬ IsUnit x → x * t = 0) (h0 : t ≠ 0)
    (A₀ : Over (Sp (R ⧸ Ideal.span {t}))) [GrpObj A₀] (Ak : Over (Sp (IsLocalRing.ResidueField R))) [GrpObj Ak]
    (φ₀ : A₀.left ⟶ A.left) (φk : Ak.left ⟶ A.left)
    (H₀ : IsGrpPullback A₀ A (spMap (algebraMap R (R ⧸ Ideal.span {t}))) φ₀)
    (Hk : IsGrpPullback Ak A (spMap (algebraMap R (IsLocalRing.ResidueField R))) φk)
    (hA₀ : IsAbelianScheme A₀) (hg₀ : SmoothOfRelativeDimension g A₀.hom)
    (hAk : IsAbelianScheme Ak) (hgk : SmoothOfRelativeDimension g Ak.hom) (c' : HO1 A₀.hom) :
    ∃ d, (pullBC H₀.1 (idSys A.left)).coef.pull1 d = (resSys A₀.hom (pullSys H₀.1 (idSys A.left))).pull1 c' := by sorry
