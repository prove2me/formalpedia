-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.h1_lift_add
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:39:37.587799+00:00
-- url     : https://prove2.me/submissions/5d923af7-7bb8-4300-87cf-27fafc9716ff

import Mathlib
import Definitions.hex_26.hex_aa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_MulSubMulTo
import Definitions.hex_55.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EtDefs
import Definitions.hex_bd.hex_42.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_TowerSmulZero
import Definitions.hex_96.hex_ac.Def_BuildAid_D2
import Definitions.hex_0b.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_H1LiftNaturality
import Theorems.hex_ef.hex_fe.Thm_CrystallineSemistableComparison_HT_comp_add
import Theorems.hex_8b.hex_1f.Thm_CrystallineSemistableComparison_HT_lin_add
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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (ht : TFil l) {e : E.EtFam l K} (he : EtP e)
include he
theorem solution : ∀ {M : Model l K} {r j : ℕ} {v v' : M.T j} {x x' : Fam M r j},
    IsLift ht e r v x → IsLift ht e r v' x' → IsLift ht e r (v + v') (x + x') := by
  exact fun {M r j v v' x x'} h h' => ⟨comp_add h.1 h'.1, fun n =>
    lin_add ((βMorF (B.schFn M.p) (okToOC l K) r n).pull j) ((tMor ht ((B.schFn M.p).pt (okToOC l K)) r n).pull j) (h.2 n) (h'.2 n)
      (map_add (e M n j) (v.lev n) (v'.lev n))⟩
