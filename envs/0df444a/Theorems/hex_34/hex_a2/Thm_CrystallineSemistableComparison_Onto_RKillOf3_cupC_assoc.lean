-- Prove2me | Theorems.hex_34.hex_a2.Thm_CrystallineSemistableComparison_Onto_RKillOf3_cupC_assoc
-- name    : CrystallineSemistableComparison.Onto.RKillOf3.cupC_assoc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T22:57:17.71418+00:00
-- url     : https://prove2.me/theorems/34a2e9a3-f316-5ed1-a0e3-84222e58a1b7
-- title:
--   RKill Of3: cup C assoc
-- statement:
--   The RKill Of3 construction uses the cup C assoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/NullClassVanishing/ClsZeroOfNull.lean#L84-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/NullClassVanishing/ClsZeroOfNull.lean#L84-L95

import Definitions.hex_3f.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_TowerRallisLemma
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_c0.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NullClassVanishing_ClsZeroOfNull
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.RKillOf3
open Pb HT CH
universe u v w
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {A : C ⥤ CommAlgCat.{0} R}

theorem CrystallineSemistableComparison.Onto.RKillOf3.cupC_assoc {a₁ b₁ a₂ b₂ a₃ b₃ a₁₂ b₁₂ a₂₃ b₂₃ a₄ b₄ : IdF A}
    (h₁ : MulOk a₁ b₁ a₂ b₂ a₁₂ b₁₂) (h₂ : MulOk a₁₂ b₁₂ a₃ b₃ a₄ b₄) (h₃ : MulOk a₂ b₂ a₃ b₃ a₂₃ b₂₃)
    (h₄ : MulOk a₁ b₁ a₂₃ b₂₃ a₄ b₄) {p q r m k n : ℕ} (g₁ : p + q = m) (g₂ : m + r = n) (g₃ : q + r = k)
    (g₄ : p + k = n) (f : Cn (sq a₁ b₁) p) (g : Cn (sq a₂ b₂) q) (l : Cn (sq a₃ b₃) r) :
    h₂.pair.cupC g₂ (h₁.pair.cupC g₁ f g) l = h₄.pair.cupC g₄ f (h₃.pair.cupC g₃ g l) := by sorry
