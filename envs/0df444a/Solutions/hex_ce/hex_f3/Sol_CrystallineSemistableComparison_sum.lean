-- Prove2me | solution 1 for CrystallineSemistableComparison.sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:43:38.722629+00:00
-- url     : https://prove2.me/submissions/5715e607-8a1b-409d-987e-2617a9aae9cc

import Mathlib
import Definitions.hex_a2.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtProps
import Definitions.hex_a1.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_SheafSumLemmas
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_7b.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_SecMapZero
import Theorems.hex_9b.hex_7e.Thm_CrystallineSemistableComparison_WeightedPowerFormIntegrability_secRes_zero
import Theorems.hex_fa.hex_b8.Thm_CrystallineSemistableComparison_WeightedPowerFormIntegrability_mk_eq_of_ev
import Theorems.hex_ca.hex_5a.Thm_CrystallineSemistableComparison_WeightedPowerFormIntegrability_ev_pull_sch
import Theorems.hex_04.hex_0a.Thm_CrystallineSemistableComparison_WeightedPowerFormIntegrability_sec_sum
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_59.hex_14.Thm_GlobalTheory_EtC_CupSpec_map_res
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open CrystallineSemistableComparison
open GlobalTheory.EtC
open WeightedPowerFormIntegrability
namespace CrystallineSemistableComparison
theorem _root_.solution : SumInputFromFormal := by
  intro hF R _ F X r Y j hj n
  have hS := hF.et.sch
  constructor
  · intro x x' h
    rw [← sub_eq_zero]
    obtain ⟨α, hα⟩ := CohomologyClass.mk_surjective (x - x')
    have hz : ∀ s, pull R (sch.map (j s)) F n (x - x') = 0 := fun s => by
      rw [map_sub, sub_eq_zero]; exact congrFun h s
    rw [← hα] at hz ⊢
    have key : ∀ s, ∃ y : Sec ((res R F).X (n - 1)) (Y s),
        Sec.map ((res R F).d (n - 1) n) y = Sec.res (j s) (ev α.1 0 n (by simp) X (𝟙 X)) := by
      intro s
      obtain ⟨y, hy⟩ := ((hS R (Y s) (res R F) (n - 1) n (n + 1) (by omega) rfl).2
        (zcomp (Cocycle.ofHom ((chains R).map (sch.map (j s)))) α (zero_add n))).2.1 (hz s)
      exact ⟨y, hy.trans (ev_pull_sch (j s) α)⟩
    choose y hy using key
    obtain ⟨y0, hy0⟩ := (sec_sum ((res R F).X (n - 1)) j hj).2 y
    have hy0' : ∀ s, Sec.res (j s) y0 = y s := fun s => congrFun hy0 s
    refine ((hS R X (res R F) (n - 1) n (n + 1) (by omega) rfl).2 α).2.2 ⟨y0, ?_⟩
    apply (sec_sum ((res R F).X n) j hj).1
    funext s
    show Sec.res (j s) (Sec.map ((res R F).d (n - 1) n) y0) = Sec.res (j s) (ev α.1 0 n (by simp) X (𝟙 X))
    rw [GlobalTheory.EtC.CupSpec.map_res, hy0' s, hy s]
  · intro x
    choose α hα using fun s => CohomologyClass.mk_surjective (x s)
    obtain ⟨a0, ha0⟩ := (sec_sum ((res R F).X n) j hj).2 fun s => ev (α s).1 0 n (by simp) (Y s) (𝟙 (Y s))
    have ha0' : ∀ s, Sec.res (j s) a0 = ev (α s).1 0 n (by simp) (Y s) (𝟙 (Y s)) := fun s => congrFun ha0 s
    have hcl : Sec.map ((res R F).d n (n + 1)) a0 = 0 := by
      apply (sec_sum ((res R F).X (n + 1)) j hj).1
      funext s
      show Sec.res (j s) (Sec.map ((res R F).d n (n + 1)) a0) = Sec.res (j s) 0
      rw [GlobalTheory.EtC.CupSpec.map_res, ha0' s]
      exact (((hS R (Y s) (res R F) (n - 1) n (n + 1) (by omega) rfl).2 (α s)).1).trans (secRes_zero _).symm
    obtain ⟨β, hβ0, -⟩ := (hS R X (res R F) (n - 1) n (n + 1) (by omega) rfl).1 a0 hcl
    refine ⟨CohomologyClass.mk β, funext fun s => ?_⟩
    rw [← hα s]
    show CohomologyClass.mk (zcomp (Cocycle.ofHom ((chains R).map (sch.map (j s)))) β (zero_add n)) = _
    apply mk_eq_of_ev hS
    rw [ev_pull_sch, hβ0 X (𝟙 X), ← ha0' s]
    congr 1
    simp [Sec.res]
end CrystallineSemistableComparison
