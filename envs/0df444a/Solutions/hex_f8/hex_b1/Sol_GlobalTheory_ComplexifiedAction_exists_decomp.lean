-- Prove2me | solution 1 for GlobalTheory.ComplexifiedAction.exists_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:41:26.857366+00:00
-- url     : https://prove2.me/submissions/5d8ce07e-9fbf-487e-9502-be2763b16003

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_4a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivedActionDiscreteSeriesProperties
import Definitions.hex_f7.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivedActionBracket
import Definitions.hex_e7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ComplexifiedDerivedActionLieHomGramAdjoint
import Theorems.hex_91.hex_f2.Thm_GlobalTheory_ComplexifiedAction_lie_re
import Theorems.hex_58.hex_5a.Thm_GlobalTheory_ComplexifiedAction_lie_im

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.ComplexifiedAction
open PI.UpqRep GlobalTheory.DerivedAction
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace GlobalTheory.ComplexifiedAction
theorem _root_.solution (Y : Mx k r) : ∃ X₁ X₂, InLieHpk k r X₁ ∧ InLieHpk k r X₂ ∧ Y = X₁ + Complex.I • X₂ := by
  refine ⟨_, _, lie_re Y, lie_im Y, ?_⟩
  have e : Complex.I * (1 / (2 * Complex.I)) = 1 / 2 := by field_simp
  rw [smul_smul, e]
  module
end GlobalTheory.ComplexifiedAction
