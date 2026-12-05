-- Prove2me | Theorems.hex_0d.hex_cf.Thm_P2M_CrystallineSemistableComparison_Onto_RKillOf3_pullC_cupC__6e48a5fedc49
-- name    : P2M_CrystallineSemistableComparison_Onto_RKillOf3_pullC_cupC__6e48a5fedc49
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:17:02.30633+00:00
-- url     : https://prove2.me/theorems/0dcfdf24-b4be-5480-807f-dc8d160ec219
-- title:
--   P2 M Crystalline Semistable Comparison Onto RKill Of3 pull C cup C  6e48a5fedc49: P2 M Crystalline Semistable Comparison Onto RKill Of3 pull C cup C  6e48a5fedc49
-- statement:
--   The P2 M Crystalline Semistable Comparison Onto RKill Of3 pull C cup C  6e48a5fedc49 construction uses the P2 M Crystalline Semistable Comparison Onto RKill Of3 pull C cup C  6e48a5fedc49 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/NullClassVanishing/ClsZeroOfNull.lean#L136-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/NullClassVanishing/ClsZeroOfNull.lean#L136-L139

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
variable {K : Type} [Field K] {Z Y : Scheme.{0}}

theorem P2M_CrystallineSemistableComparison_Onto_RKillOf3_pullC_cupC__6e48a5fedc49 {p : Z ⟶ Spec (CommRingCat.of K)} {q : Y ⟶ Spec (CommRingCat.of K)} (u : Y ⟶ Z) (hu : u ≫ p = q)
    {a a' c i j n : ℕ} (ha : a + a' = c) (h : i + j = n) (f : CH.Cn (G p a) i) (g : CH.Cn (G p a') j) :
    pullC u hu c n (cupC p ha h f g) = cupC q ha h (pullC u hu a i f) (pullC u hu a' j g) := by sorry

alias «CrystallineSemistableComparison».«Onto».«RKillOf3».«pullC_cupC'» := P2M_CrystallineSemistableComparison_Onto_RKillOf3_pullC_cupC__6e48a5fedc49
