-- Prove2me | Theorems.hex_1c.hex_e4.Thm_GlobalTheory_T_tateModuleMap_injective_card_coker_of_isogeny
-- name    : GlobalTheory.T.tateModuleMap_injective_card_coker_of_isogeny
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:40:51.034484+00:00
-- url     : https://prove2.me/theorems/1ce4305a-404f-566c-b444-134c0c6a5707
-- title:
--   T: tate Module Map injective card coker of isogeny
-- statement:
--   The T construction uses the tate Module Map injective card coker of isogeny property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateModuleMapInjectiveCardCokerOfIsogenyStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateModuleMapInjectiveCardCokerOfIsogenyStatement.lean#L10-L11

import Mathlib
import Definitions.hex_0f.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleMapInjectiveCardCokerOfIsogeny
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_56.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleMapInjectiveCardCokerOfIsogenyStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_62.hex_17.Thm_GlobalTheory_ZM_OpenFamily_Covered_tmap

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tateModuleMap_injective_card_coker_of_isogeny : ∀ (K : Type) [Field K] (l : ℕ) [Fact l.Prime], (l : K) ≠ 0 → ∀ (A B : AbVar K) (f : A ⟶ B), IsIsogeny f → Function.Injective (tmap l A B f) ∧ Nat.card (Tl l B ⧸ LinearMap.range (tmap l A B f)) = l ^ padicValNat l (deg f) := by sorry
