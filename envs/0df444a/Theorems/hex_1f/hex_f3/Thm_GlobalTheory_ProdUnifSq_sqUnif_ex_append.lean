-- Prove2me | Theorems.hex_1f.hex_f3.Thm_GlobalTheory_ProdUnifSq_sqUnif_ex_append
-- name    : GlobalTheory.ProdUnifSq.sqUnif_ex_append
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:33:33.13685+00:00
-- url     : https://prove2.me/theorems/1ff35b63-5d30-5e99-ba42-55ff99ebbfbc
-- title:
--   Prod Unif Sq: sq Unif ex append
-- statement:
--   The Prod Unif Sq construction uses the sq Unif ex append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductAbelianUniformization.lean#L162-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductAbelianUniformization.lean#L162-L165

import Mathlib
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_d1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolomorphicUniformisationPowerThetaKeyDatu
import Definitions.hex_85.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductAbelianUniformization
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ProdUnifSq
variable {g : ℕ}
variable (A : Over (Sp ℂ)) [GrpObj A]

theorem GlobalTheory.ProdUnifSq.sqUnif_ex_append {L : LB A.left} (u : HolUnif A L g) (x y : Fin g → ℂ) :
    (sqUnif A u).ex (Fin.append x y) = lift (u.ex x) (u.ex y) := by sorry
