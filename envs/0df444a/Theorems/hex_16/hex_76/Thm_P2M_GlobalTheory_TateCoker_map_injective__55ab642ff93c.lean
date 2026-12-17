-- Prove2me | Theorems.hex_16.hex_76.Thm_P2M_GlobalTheory_TateCoker_map_injective__55ab642ff93c
-- name    : P2M_GlobalTheory_TateCoker_map_injective__55ab642ff93c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:38:23.217484+00:00
-- url     : https://prove2.me/theorems/16767ee3-2f7f-5144-874a-f2929e5d9429
-- title:
--   P2 M Global Theory Tate Coker map injective  55ab642ff93c: P2 M Global Theory Tate Coker map injective  55ab642ff93c
-- statement:
--   The P2 M Global Theory Tate Coker map injective  55ab642ff93c construction uses the P2 M Global Theory Tate Coker map injective  55ab642ff93c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateModuleMapCokerCardEqKerTorsionCard.lean#L154-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateModuleMapCokerCardEqKerTorsionCard.lean#L154-L158

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_8d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleLevelSurjectiveOfDivisible
import Definitions.hex_77.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleMapCokerCardEqKerTorsionCard
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TateCoker
variable {l : ℕ} [hl : Fact l.Prime] {M N : Type} [CommGroup M] [CommGroup N] (φ : M →* N)
variable {φ}
variable (hs : Function.Surjective φ) [Finite φ.ker]
include hs
omit hs

theorem P2M_GlobalTheory_TateCoker_map_injective__55ab642ff93c : Function.Injective (Tate.map l φ) := by sorry

alias «GlobalTheory».«TateCoker».«map_injective'» := P2M_GlobalTheory_TateCoker_map_injective__55ab642ff93c
