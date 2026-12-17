-- Prove2me | Theorems.hex_3c.hex_a0.Thm_GlobalTheory_AV_QuadSum_lam_prod_right
-- name    : GlobalTheory.AV.QuadSum.lam_prod_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:33:26.861029+00:00
-- url     : https://prove2.me/theorems/3ca097b4-da16-52de-94a8-b17c5ba194b9
-- title:
--   Quad Sum: lam prod right
-- statement:
--   The Quad Sum construction uses the lam prod right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoSmulPullbackSymmetricClassIntegralCombination.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoSmulPullbackSymmetricClassIntegralCombination.lean#L28-L35

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_fb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyMumfordClassBilinearStatement
import Definitions.hex_00.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordClassSymmetricPullbackQuadraticStatement
import Definitions.hex_fd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoSmulPullbackSymmetricClassIntegralCombination
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.QuadSum
variable {K : Type} [Field K]

theorem GlobalTheory.AV.QuadSum.lam_prod_right {A : AbVar K} (c : Pic A.X.left) {Y : Over (Sp K)} (x : Y ⟶ A.X) {J : Type}
    (s : Finset J) (y : J → (Y ⟶ A.X)) :
    AbVar.lam c x (∏ j ∈ s, y j) = ∑ j ∈ s, AbVar.lam c x (y j) := by sorry
