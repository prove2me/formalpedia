-- Prove2me | Theorems.hex_42.hex_e5.Thm_GlobalTheory_GoodPoint_thetaGrp_pt_pow
-- name    : GlobalTheory.GoodPoint.thetaGrp_pt_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:17:21.650354+00:00
-- url     : https://prove2.me/theorems/42e50600-e96e-430d-a1b3-f0516504befd
-- title:
--   Good Point: theta Grp pt pow
-- statement:
--   The Good Point construction uses the theta Grp pt pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/GoodPtOfIrredOfMulPull.lean#L334-L371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/GoodPtOfIrredOfMulPull.lean#L334-L371

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_0e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GoodPtOfIrredOfMulPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.GoodPoint
variable {K : Type} [Field K]
variable [IsAlgClosed K] (P : PolAV (Spec (CommRingCat.of K))) (n : ℕ) [Etale (mulA P.A n).left]
  [Surjective (mulA P.A n).left]

theorem GlobalTheory.GoodPoint.thetaGrp_pt_pow [QuasiCompact (mulA P.A n).left]
    (α : LB.Gen (LB.LinComb P.L (K := Fin 2) ![𝟙 P.A.left, (mulA P.A n).left] ![(n : ℤ) ^ 2, -1])) (hα : α.IsGen)
    {k : ℤ} (hk : k = (n : ℤ) ^ 2) (θ : ThetaGrp P.A P.L k (baseOver (Spec (CommRingCat.of K)))) :
    (θ.pt ^ n) ^ n = 1 := by sorry
