-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.RKillOf3.null_of_B
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T17:47:16.035885+00:00
-- url     : https://prove2.me/submissions/073b8517-b2c2-4820-81ed-393774d3eef7

import Definitions.hex_3f.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_TowerRallisLemma
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_c0.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NullClassVanishing_ClsZeroOfNull
import Theorems.hex_f4.hex_82.Thm_CrystallineSemistableComparison_Onto_RKillOf3_rel_right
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
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {F₁ F₂ F₃ : C ⥤ ModuleCat.{w} R}
  (P : Pairing F₁ F₂ F₃)
namespace CrystallineSemistableComparison.Onto.RKillOf3
theorem _root_.solution {Q : ObjectProperty C} (hQ : Cosieve Q) {p q N : ℕ} (h : p + q = N + 1) (f : Cn F₁ p)
    (hf : f ∈ (cx F₁).B p) {g : Cn F₂ q} (hg0 : d F₂ q g = 0) (hg : g ∈ relS F₂ Q q) :
    ∃ b ∈ relS F₃ Q N, d F₃ N b = P.cupC h f g := by
  cases p with
  | zero =>
    have hf0 : f = 0 := (Submodule.mem_bot R).1 hf
    subst hf0
    exact ⟨0, zero_mem _, by rw [map_zero, map_zero, LinearMap.zero_apply]⟩
  | succ m =>
    obtain ⟨β, rfl⟩ := LinearMap.mem_range.1 (hf : f ∈ LinearMap.range ((cx F₁).d m))
    refine ⟨P.cupC (p := m) (q := q) (by omega) β g, rel_right P hQ _ _ hg, ?_⟩
    rw [CrystallineSemistableComparison.P.leibniz, hg0, map_zero, smul_zero, add_zero]
end CrystallineSemistableComparison.Onto.RKillOf3
