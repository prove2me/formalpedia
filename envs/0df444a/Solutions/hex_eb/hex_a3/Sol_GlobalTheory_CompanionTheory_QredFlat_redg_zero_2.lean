-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.QredFlat.redg_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:46:19.07104+00:00
-- url     : https://prove2.me/submissions/e48c12b9-2246-463e-9655-d53d8ef2d63b

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_c0.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientReductionBijectiveOfFlat
import Theorems.hex_46.hex_ce.Thm_GlobalTheory_CompanionTheory_QredFlat_mem_lp
import Theorems.hex_a8.hex_1c.Thm_GlobalTheory_CompanionTheory_QredFlat_prj_surj
import Theorems.hex_9b.hex_37.Thm_GlobalTheory_CompanionTheory_QredFlat_prj_zero
import Theorems.hex_37.hex_60.Thm_GlobalTheory_CompanionTheory_QredFlat_redg_prj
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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QredFlat
variable {W : Type} [CommRing W]
variable {l : ℕ}
namespace GlobalTheory.CompanionTheory.QredFlat
theorem _root_.solution (L : Cx.{1} W) {b m : ℕ} (h : b ≤ m) (i : ℕ) (w : (quo l L m).X i) :
    (redg l L h).f i w = 0 ↔ w ∈ lpow (W := W) l ((quo l L m).X i) b := by
  obtain ⟨y, rfl⟩ := prj_surj (l := l) L m i w
  constructor
  · intro hw
    obtain ⟨t, rfl⟩ := mem_lp.1 ((prj_zero L b i y).1 hw)
    exact mem_lp.2 ⟨(prj l L m).f i t, (map_smul _ _ _).symm⟩
  · intro hw
    obtain ⟨s, hs⟩ := mem_lp.1 hw
    obtain ⟨t, rfl⟩ := prj_surj (l := l) L m i s
    rw [← hs, map_smul, redg_prj, ← map_smul]
    exact (prj_zero L b i _).2 ⟨t, rfl⟩
end GlobalTheory.CompanionTheory.QredFlat
