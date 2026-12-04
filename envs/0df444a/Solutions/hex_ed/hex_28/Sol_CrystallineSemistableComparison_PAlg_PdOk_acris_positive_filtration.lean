-- Prove2me | solution 1 for CrystallineSemistableComparison.PAlg.PdOk.acris_positive_filtration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:54:23.182678+00:00
-- url     : https://prove2.me/submissions/d9384c1c-efbe-48d6-bd45-b2eac71dd1ed

import Mathlib
import Definitions.hex_c8.hex_b3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationSquareOfValuationMod
import Definitions.hex_80.hex_67.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_FiltrationSpanDividedPowers
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration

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
namespace CrystallineSemistableComparison.PAlg
namespace PdOk
theorem _root_.solution {f : A.A →+* B.A} (h : PdOk f) (h1 : ∀ x ∈ A.Fil0 1, h.acr0 x ∈ B.PFil0) :
    ∀ x ∈ A.PFil0, h.acr0 x ∈ B.PFil0 := by
  have : A.PFil0 ≤ B.PFil0.comap h.acr0 := sup_le (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) h1
  exact this
end PdOk
end CrystallineSemistableComparison.PAlg
