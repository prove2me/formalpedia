-- Prove2me | solution 1 for CrystallineSemistableComparison.PAlg.dp_fil_pfil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:25:27.135679+00:00
-- url     : https://prove2.me/submissions/20cd9159-4999-4843-af0e-062e4b942cc0

import Mathlib
import Definitions.hex_c8.hex_b3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationSquareOfValuationMod
import Definitions.hex_80.hex_67.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_FiltrationSpanDividedPowers
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Theorems.hex_3d.hex_4a.Thm_CrystallineSemistableComparison_PAlg_isPd_pdFil
import Theorems.hex_f4.hex_dc.Thm_CrystallineSemistableComparison_PAlg_isPd_pdPFil
import Theorems.hex_2b.hex_5e.Thm_CrystallineSemistableComparison_PAlg_mkAcr_surjective
import Theorems.hex_0e.hex_26.Thm_CrystallineSemistableComparison_RL_pd_mor
import Theorems.hex_14.hex_ef.Thm_CrystallineSemistableComparison_RL_pdi
import Theorems.hex_7e.hex_2f.Thm_GlobalTheory_CompanionTheory_PerfFil_GradedFiltration_mkAcr_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (A : PAlg l)
variable {A} {B : PAlg l}
variable (A)
namespace CrystallineSemistableComparison.PAlg
theorem _root_.solution (n : ℕ) : DividedPowers.IsDPMorphism (A.pdFil n) (A.pdPFil n) (RingHom.id _) :=
  RL.pd_mor _ _ _ _ _ _ (RingHom.id _) _ (A.mkAcr_surjective n) (RL.pdi A).1 (A.isPd_pdFil n) (A.isPd_pdPFil n)
    (fun x hx => Ideal.mem_sup_right hx) fun _ => rfl
end CrystallineSemistableComparison.PAlg
