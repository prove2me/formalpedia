-- Prove2me | Theorems.hex_1b.hex_45.Thm_GlobalTheory_NefNumericsModel_product_nonneg_curve
-- name    : GlobalTheory.NefNumericsModel.product_nonneg_curve
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T19:06:25.365392+00:00
-- url     : https://prove2.me/theorems/1b4542f7-90a0-55ce-90de-c233e7f1f0cf
-- title:
--   Nef Numerics Model: product nonneg curve
-- statement:
--   The Nef Numerics Model construction uses the product nonneg curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/LbH0EqChiStructureModuleOfKrullDimZero.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/LbH0EqChiStructureModuleOfKrullDimZero.lean#L46-L54

import Mathlib
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_68.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LbH0EqChiStructureModuleOfKrullDimZero_eee0851dcddfa887
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320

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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter Asymptotics
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory GlobalTheory.NefNumericsModel
variable {k : Type} [Field k] {X : Scheme.{0}} [Algebra k Γ(X, ⊤)]

theorem GlobalTheory.NefNumericsModel.product_nonneg_curve [IsIntegral X] (hp : IsProjOver (strHom k X))
    (hD : topologicalKrullDim X = (1 : ℕ)) (N : Fin 1 → LB X) (hN : ∀ i, IsNef k (N i)) :
    0 ≤ interNum k (structureModule X) N := by sorry
