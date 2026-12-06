-- Prove2me | solution 1 for CrystallineSemistableComparison.B.local_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:59:56.687152+00:00
-- url     : https://prove2.me/submissions/44152323-0273-4d3f-b521-8c367e8b8ccd

import Mathlib
import Definitions.hex_14.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDpOfCompOnGens
import Definitions.hex_51.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_PropsA
import Definitions.hex_bb.hex_32.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_PropsE
import Definitions.hex_e3.hex_9d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FGlue
import Definitions.hex_ce.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FGlob
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_da.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FLineUniv
import Definitions.hex_0f.hex_6d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FReesUp
import Definitions.hex_08.hex_c8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FReesDown
import Definitions.hex_96.hex_ac.Def_BuildAid_D2
import Definitions.hex_b6.hex_d2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubsingletonH
import Theorems.hex_1a.hex_c8.Thm_CrystallineSemistableComparison_B_exists_dp
import Theorems.hex_03.hex_5a.Thm_CrystallineSemistableComparison_B_Eps_qU_mem
import Theorems.hex_f5.hex_02.Thm_CrystallineSemistableComparison_B_Eps_qU_val
import Theorems.hex_14.hex_22.Thm_CrystallineSemistableComparison_B_P_cont_line
import Theorems.hex_65.hex_65.Thm_CrystallineSemistableComparison_B_P_desc
import Theorems.hex_1c.hex_9c.Thm_CrystallineSemistableComparison_B_P_elift
import Theorems.hex_e2.hex_55.Thm_CrystallineSemistableComparison_B_P_eps_facts
import Theorems.hex_1b.hex_08.Thm_CrystallineSemistableComparison_B_P_glue
import Theorems.hex_12.hex_68.Thm_CrystallineSemistableComparison_B_P_lift_flat
import Theorems.hex_65.hex_92.Thm_CrystallineSemistableComparison_B_P_line_univ
import Theorems.hex_8a.hex_69.Thm_CrystallineSemistableComparison_B_P_local_ni
import Theorems.hex_81.hex_ae.Thm_CrystallineSemistableComparison_B_P_rees_up
import Theorems.hex_32.hex_c9.Thm_CrystallineSemistableComparison_B_P_theta_ex
import Theorems.hex_c0.hex_23.Thm_CrystallineSemistableComparison_B_P_thick_act
import Theorems.hex_28.hex_43.Thm_CrystallineSemistableComparison_B_P_thick_line
import Theorems.hex_d3.hex_0e.Thm_CrystallineSemistableComparison_B_P_tower_act
import Theorems.hex_97.hex_c1.Thm_CrystallineSemistableComparison_B_P_tower_ex
import Theorems.hex_89.hex_0a.Thm_CrystallineSemistableComparison_RL_glue
import Theorems.hex_c0.hex_71.Thm_CrystallineSemistableComparison_RL_theta_ex
import Theorems.hex_0e.hex_5d.Thm_GlobalTheory_CompanionTheory_EpsFacts_eps_facts
import Theorems.hex_ad.hex_28.Thm_GlobalTheory_CompanionTheory_LiftFlat_lift_flat
import Theorems.hex_c3.hex_45.Thm_GlobalTheory_CompanionTheory_QDerivative_raise_e
import Theorems.hex_ca.hex_a6.Thm_GlobalTheory_CompanionTheory_QDerivative_shift_e
import Theorems.hex_59.hex_2a.Thm_GlobalTheory_CompanionTheory_ThickAct_thick_act
import Theorems.hex_db.hex_55.Thm_GlobalTheory_CompanionTheory_TowerAct_tower_act
import Theorems.hex_25.hex_e6.Thm_GlobalTheory_CompanionTheory_TowerEx_tower_ex
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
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
attribute [local simp] GlobalTheory.CompanionTheory.QDerivative.raise_e
attribute [local simp] GlobalTheory.CompanionTheory.QDerivative.shift_e
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.B
open PAlg CH
variable {l : ℕ} [Fact l.Prime]
namespace CrystallineSemistableComparison.B
theorem _root_.solution (hD : D.Out l) : Local l := by
  intro d j
  obtain ⟨N, hN⟩ := P.glue.{0, 0, 1, 0, 1, 0, 1} d j
  refine ⟨N, fun {O} _ F κ ε k n ρ hρ hn hk s => ?_⟩
  obtain ⟨𝓛⟩ := P.elift s.a (fun k => (s.T k : s.R)) (bs l k n).I (κb κ k n) s.et
  obtain ⟨δ, hδ⟩ := exists_dp 𝓛.i (P.lift_flat 𝓛.i 𝓛.t 𝓛.et).1 (bs l k n).I (bs l k n).γ
  have hp : (bs l k n).p ≠ 0 := (Fact.out : l.Prime).ne_zero
  have hnil : IsNilpotent ((bs l k n).p : (bs l k n).R) := ⟨n, (base l).pow_l_acr n⟩
  obtain ⟨𝒯⟩ := P.tower_ex κ s
  obtain ⟨A, hA⟩ := P.thick_act s (b := bs l k n) rfl 𝓛 δ hδ hp hnil (ε.qU n) (ε.qU_mem k n)
  obtain ⟨A', hA'⟩ := P.tower_act 𝒯 ε
  obtain ⟨θ, hθ, hθγ⟩ := P.theta_ex 𝒯 k n 𝓛 δ hδ hp hnil ε A A' hA hA'
  have hε := P.eps_facts ε
  have hq : (ε.qU n : (bs l k n).R) = (base l).cris n (ε.qk 1) ^ (bs l k n).p :=
    (ε.qU_val n).trans ((congrArg ((base l).cris n) (hε.2.1 0).symm).trans (map_pow _ _ _))
  have hμ : (base l).cris n ε.μ = (ε.qU n : (bs l k n).R) - 1 := by
    rw [Eps.μ, map_sub, map_one, ε.qU_val]
  have hξ : (∑ i ∈ Finset.range (bs l k n).p, (base l).cris n (ε.qk 1) ^ i) ∈ (bs l k n).I := by
    have := fil_le k (base l) n (hε.2.2.1 (base l) n)
    simpa only [map_sum, map_pow] using this
  obtain ⟨L, hL⟩ := P.line_univ (thU (Lc F κ k n) (ε.qU n) (ε.qU_mem k n)) (fun _ _ i g => (flt F κ ε k n ρ hρ).FAcyc i g)
    (P.thick_line F (bs l k n) rfl (κb κ k n) ((base l).cris n) ρ hρ ε.μ (ε.μ_mem k (base l) n) (ε.qU n) (ε.qU_mem k n)
      ((base l).cris n (ε.qk 1)) Fact.out hq hμ hξ)
  obtain ⟨L', hL'⟩ := P.cont_line F κ ε k n ρ hρ
  obtain ⟨ni⟩ := P.local_ni 𝒯 k n 𝓛 δ hδ hp hnil ε ρ hρ A.γ A'.γ ⟨fun _ => θ, fun _ _ a => hθγ a⟩ hn hθ
    (fun a j => (hA _ _ (𝟙 _) j).trans (congrArg (· * 𝓛.t j) (Units.val_pow_eq_pow_val _ _)))
    (fun a j => (hA' _ _ (𝟙 _) j).trans (congrArg (· * (𝒯.c j 0).val) (Units.val_pow_eq_pow_val _ _)))
  exact hN (flt F κ ε k n ρ hρ).rees (gE F κ k n) (jE _) _ _ A L _ _ A' L' θ hθγ _
    (fun T => (P.rees_up (flt F κ ε k n ρ hρ) (𝟭 _) 0).2.2 _ _ (hL T)) (P.desc hD F κ ε k n ρ hρ hk)
    (fun T => (P.rees_up ((flt F κ ε k n ρ hρ).comap (gE F κ k n)) (𝟭 _) 0).2.2 _ _ (hL' T)) ni
end CrystallineSemistableComparison.B
