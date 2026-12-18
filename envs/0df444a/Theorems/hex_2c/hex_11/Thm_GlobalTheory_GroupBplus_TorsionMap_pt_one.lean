-- Prove2me | Theorems.hex_2c.hex_11.Thm_GlobalTheory_GroupBplus_TorsionMap_pt_one
-- name    : GlobalTheory.GroupBplus.TorsionMap.pt_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:01:26.171479+00:00
-- url     : https://prove2.me/theorems/2c11d02a-6f6f-530a-a103-f41f5fd12d30
-- title:
--   Torsion Map: pt one
-- statement:
--   The Torsion Map construction uses the pt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/FaithfulSMulAlgClosure.lean#L204-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/FaithfulSMulAlgClosure.lean#L204-L206

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_89.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsWeilChar
import Definitions.hex_0e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelLabelExtendsOfOrthogonalToExtended
import Definitions.hex_90.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCycPerfd
import Definitions.hex_96.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasChainW
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Theorems.hex_79.hex_2a.Thm_GlobalTheory_CurveHomLift_pt_one
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_40.hex_10.Thm_GlobalTheory_TorusNil_pt_one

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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus
variable {p : ℕ} {O : Type} [CommRing O]
variable {A : Over (Sp O)} [GrpObj A] {G : PDivGroup p O}
open GlobalTheory.GroupBplus.TorsionMap
variable (θ : TorsionMap A G)

theorem GlobalTheory.GroupBplus.TorsionMap.pt_one (n : ℕ) (B : Type) [CommRing B] [Algebra O B] (hp : p ≠ 0) : toConv (θ.pt n B ⟨1, one_pow _⟩) = 1 := by sorry
