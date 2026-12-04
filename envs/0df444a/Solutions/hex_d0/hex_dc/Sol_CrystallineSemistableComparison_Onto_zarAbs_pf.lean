-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.zarAbs_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:03:59.738351+00:00
-- url     : https://prove2.me/submissions/8976a6cd-c93c-4bdf-9a8b-36cb30a3bc24

import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_a0.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarAbs
import Theorems.hex_0e.hex_34.Thm_CrystallineSemistableComparison_Onto_resU_pull_trans
import Theorems.hex_7a.hex_c5.Thm_CrystallineSemistableComparison_Onto_resU_bij_of_le
import Theorems.hex_de.hex_1d.Thm_CrystallineSemistableComparison_Onto_bij_resU_of_sq
import Theorems.hex_b2.hex_9c.Thm_CrystallineSemistableComparison_Onto_bij_trunc
import Theorems.hex_c3.hex_92.Thm_CrystallineSemistableComparison_Onto_inU_le_stA
import Theorems.hex_2e.hex_bc.Thm_CrystallineSemistableComparison_Onto_stA_le_inU
import Theorems.hex_cf.hex_2d.Thm_CrystallineSemistableComparison_Onto_cov_le_stA
import Theorems.hex_1f.hex_be.Thm_CrystallineSemistableComparison_Onto_stA_le_cov
import Theorems.hex_31.hex_4a.Thm_CrystallineSemistableComparison_B_P_zar
import Theorems.hex_8f.hex_c0.Thm_CrystallineSemistableComparison_Pb_zar
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
variable {K : Type} [CommRing K] {Z : Scheme.{0}}
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution : ZarAbs := by
  intro K _ Z q ι V U hU h a n

  have hTU : StT q (a + 1) (Set.range U) ≤ StT q (a + 1) {V} := by
    rintro T ⟨hT, W, ⟨α, rfl⟩, hW⟩
    exact ⟨hT, V, rfl, h T ⟨α, hW⟩⟩
  have hc : ∀ W ∈ ({V} : Set Z.Opens), W ≤ sSup (Set.range U) := by
    intro W hW
    rw [Set.mem_singleton_iff] at hW
    subst hW
    rw [← hU, sSup_range]

  have hZ : Function.Bijective ((resU (G q a) hTU).pull n) :=
    bij_resU_of_sq q hTU a n ((Pb.zar (TF 1 (a + 1)) (Or.inl ⟨rfl, 1, a + 1, rfl⟩) (Set.range U) {V} hTU hc n).1
      (a : ℤ) ((a : ℤ) + 1))

  have hPV : (StT q (a + 1) {V}) ≤ inU q V := (stT_le_stA q (a + 1) {V}).trans (stA_le_inU q V)
  have hPVb : Function.Bijective ((resU (G q a) hPV).pull n) := by
    have e : ∀ x, (resU (G q a) hPV).pull n x =
        (resU (G q a) (stT_le_stA q (a + 1) {V})).pull n ((resU (G q a) (stA_le_inU q V)).pull n x) :=
      resU_pull_trans (G q a) _ _ _ n
    have hb := (bij_trunc q a n {V}).comp (resU_bij_of_le (G q a) (stA_le_inU q V) (inU_le_stA q V) n)
    exact (funext e : ⇑((resU (G q a) hPV).pull n) = _) ▸ hb

  have hPU : (StT q (a + 1) (Set.range U)) ≤ fun T => ∃ α, inU q (U α) T :=
    (stT_le_stA q (a + 1) (Set.range U)).trans (stA_le_cov q U)
  have hPUb : Function.Bijective ((resU (G q a) hPU).pull n) := by
    have e : ∀ x, (resU (G q a) hPU).pull n x =
        (resU (G q a) (stT_le_stA q (a + 1) (Set.range U))).pull n ((resU (G q a) (stA_le_cov q U)).pull n x) :=
      resU_pull_trans (G q a) _ _ _ n
    have hb := (bij_trunc q a n (Set.range U)).comp (resU_bij_of_le (G q a) (stA_le_cov q U) (cov_le_stA q U) n)
    exact (funext e : ⇑((resU (G q a) hPU).pull n) = _) ▸ hb

  have hsq : ⇑((resU (G q a) hPU).pull n) ∘ ⇑((resU (G q a) h).pull n) =
      ⇑((resU (G q a) hTU).pull n) ∘ ⇑((resU (G q a) hPV).pull n) := by
    funext x
    simp only [Function.comp_apply]
    rw [← resU_pull_trans (G q a) h hPU (hTU.trans hPV), ← resU_pull_trans (G q a) hPV hTU (hTU.trans hPV)]
  have hcomp : Function.Bijective (⇑((resU (G q a) hPU).pull n) ∘ ⇑((resU (G q a) h).pull n)) := by
    rw [hsq]
    exact hZ.comp hPVb
  exact (Function.Bijective.of_comp_iff' hPUb _).1 hcomp
end CrystallineSemistableComparison.Onto
