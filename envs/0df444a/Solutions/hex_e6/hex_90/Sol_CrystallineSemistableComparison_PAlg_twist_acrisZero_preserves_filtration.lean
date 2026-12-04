-- Prove2me | solution 1 for CrystallineSemistableComparison.PAlg.twist_acrisZero_preserves_filtration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:46:03.423912+00:00
-- url     : https://prove2.me/submissions/33e20d47-b0a0-4dbd-9280-02610a173524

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
theorem _root_.solution (f : A ⟶ B) (r : ℕ) : ∀ x ∈ A.Fil0 r, (pdOk_hom f).acr0 x ∈ B.Fil0 r := by
  have : A.Fil0 r ≤ (B.Fil0 r).comap (pdOk_hom f).acr0 := by
    rw [Fil0, Ideal.span_le]
    rintro _ ⟨k, hk, rfl⟩
    exact Ideal.subset_span ⟨k, hk, Subtype.ext ((awayW_dpw (Hom.f f) k (A.isUnit_natCast k.factorial_ne_zero) A.xi).trans
      (congrArg (dpw k) (mapW_xi f)))⟩
  exact this
end CrystallineSemistableComparison.PAlg
