-- Prove2me | Theorems.hex_28.hex_3d.Thm_GlobalTheory_HTLat_OmegaRank_finrank_omega_of_param
-- name    : GlobalTheory.HTLat.OmegaRank.finrank_omega_of_param
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T20:16:44.682237+00:00
-- url     : https://prove2.me/theorems/283d7fa1-100f-5011-abee-12d29decb3b5
-- title:
--   Omega Rank: finrank omega of param
-- statement:
--   The Omega Rank construction uses the finrank omega of param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAdicCompleteDualNumber.lean#L51-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAdicCompleteDualNumber.lean#L51-L74

import Mathlib
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_fc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CotangentBidualToTangentFunctionInjective
import Definitions.hex_be.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LieEig
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteDualNumber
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HTLat GlobalTheory.EigenSplit
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank

theorem GlobalTheory.HTLat.OmegaRank.finrank_omega_of_param {O : Type} [CommRing O] [Nontrivial O] {H : Over (Sp O)} [GrpObj H] {n : ℕ}
    (e : (Fin n → O) ≃ LieG H) (hadd : ∀ c d, (e (c + d)).1 = (e c).1 * (e d).1)
    (hsmul : ∀ (a : O) c, (e (a • c)).1 = ptMap (dualScale a) ≫ (e c).1) :
    Module.finrank O (omega H) = n := by sorry
