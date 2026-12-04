-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.G3.pow_of_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:58:59.410863+00:00
-- url     : https://prove2.me/submissions/3f65efa4-7ac8-4d28-918e-9bf397b26440

import Mathlib
import Definitions.hex_6f.hex_d3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_IsUnitWitt
import Definitions.hex_a8.hex_0c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BcrisRegularPeriodRing
import Definitions.hex_43.hex_a9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_WFixAlg
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.G3
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.Pb.G3
theorem _root_.solution {k : Type} [Field k] [Algebra (ZMod l) k] (c : k) (h : IsAlgebraic (ZMod l) c) :
    ∃ f : ℕ, 0 < f ∧ c ^ (l ^ f) = c := by
  have hi : IsIntegral (ZMod l) c := h.isIntegral
  haveI : FiniteDimensional (ZMod l) (IntermediateField.adjoin (ZMod l) {c}) :=
    IntermediateField.adjoin.finiteDimensional hi
  haveI : Finite (IntermediateField.adjoin (ZMod l) {c}) := Module.finite_of_finite (ZMod l)
  letI := Fintype.ofFinite (IntermediateField.adjoin (ZMod l) {c})
  haveI : CharP (IntermediateField.adjoin (ZMod l) {c}) l :=
    charP_of_injective_algebraMap (algebraMap (ZMod l) _).injective l
  obtain ⟨n, -, hn⟩ := FiniteField.card (IntermediateField.adjoin (ZMod l) {c}) l
  refine ⟨n, n.pos, ?_⟩
  have := FiniteField.pow_card
    (⟨c, IntermediateField.mem_adjoin_simple_self _ c⟩ : IntermediateField.adjoin (ZMod l) {c})
  rw [hn] at this
  exact congrArg Subtype.val this
end CrystallineSemistableComparison.Pb.G3
