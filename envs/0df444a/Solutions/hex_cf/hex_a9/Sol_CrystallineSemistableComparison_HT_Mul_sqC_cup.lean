-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.Mul.sqC_cup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:56:22.45198+00:00
-- url     : https://prove2.me/submissions/b7dd4bdf-a0a2-4229-b1bc-e94a4dc882cb

import Mathlib
import Definitions.hex_ee.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInJAlt
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_c4.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedSubVal
import Theorems.hex_6f.hex_28.Thm_CrystallineSemistableComparison_HT_Mul_pair_mk
import Theorems.hex_67.hex_06.Thm_CrystallineSemistableComparison_P_cup_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.HT.Mul
open Pb
variable {R R' : Type} [CommRing R] [CommRing R'] {C C' : Type 1} [Category.{0} C] [Category.{0} C'] {Φ : PDF R C} {Φ' : PDF R' C'}
  {σ : R →+* R'} (m : SMor Φ Φ' σ) {a₁ b₁ a₂ b₂ a₃ b₃ : IdF Φ.A} {a₁' b₁' a₂' b₂' a₃' b₃' : IdF Φ'.A}
  (h : MulOk a₁ b₁ a₂ b₂ a₃ b₃) (h' : MulOk a₁' b₁' a₂' b₂' a₃' b₃')
namespace CrystallineSemistableComparison.HT.Mul
theorem _root_.solution (c₁ c₂ c₃ : R') (hc : c₃ = c₁ * c₂) (h₁ : m.LeC c₁ a₁ a₁') (k₁ : m.LeC c₁ b₁ b₁') (h₂ : m.LeC c₂ a₂ a₂')
    (k₂ : m.LeC c₂ b₂ b₂') (h₃ : m.LeC c₃ a₃ a₃') (k₃ : m.LeC c₃ b₃ b₃')
    {p q n : ℕ} (e : p + q = n) (x : CH.H (sq a₁ b₁) p) (y : CH.H (sq a₂ b₂) q) :
    (m.sqC c₃ h₃ k₃).pull n (h.pair.cup e x y) = h'.pair.cup e ((m.sqC c₁ h₁ k₁).pull p x) ((m.sqC c₂ h₂ k₂).pull q y) := by
  refine CrystallineSemistableComparison.P.cup_pull h.pair h'.pair m.G (m.sqC c₁ h₁ k₁).τ (m.sqC c₂ h₂ k₂).τ (m.sqC c₃ h₃ k₃).τ (m.sqC c₁ h₁ k₁).nat
    (m.sqC c₂ h₂ k₂).nat (m.sqC c₃ h₃ k₃).nat (fun T x y => ?_) e x y
  obtain ⟨x, hx, rfl⟩ := sq_surj a₁ b₁ x
  obtain ⟨y, hy, rfl⟩ := sq_surj a₂ b₂ y
  refine (congrArg ((m.sqC c₃ h₃ k₃).τ T) (pair_mk h _ x y hx hy)).trans ?_
  refine Eq.trans ?_ (pair_mk h' T _ _ (h₁ T x hx) (h₂ T y hy)).symm
  refine Subtype.ext (congrArg (Ideal.Quotient.mk _) ?_)
  change algebraMap R' _ c₃ * m.ρ T (x * y) = _
  rw [hc, map_mul, map_mul]; ring
end CrystallineSemistableComparison.HT.Mul
