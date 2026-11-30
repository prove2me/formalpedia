-- Prove2me | solution 1 for GlobalTheory.DiffQuot.eq_zero_of_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:36:47.534684+00:00
-- url     : https://prove2.me/submissions/65c50194-fa77-4bba-b191-696dc611083a

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_c0.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsDenseInvariantStatement
import Definitions.hex_ee.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EquivariantSubspace
import Definitions.hex_27.hex_32.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_AnaHpartUnique
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_f1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiffQuotientBesselMapTendsto

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf Filter Topology
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.DiffQuot
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [CompleteSpace H]
omit [CompleteSpace H]
namespace GlobalTheory.DiffQuot
theorem _root_.solution {σ : Mat k r → (H →L[ℂ] H)} {x : H} (hx : x ∈ closure {v | IsSmoothVec σ v})
    (h : ∀ w, IsSmoothVec σ w → ⟪w, x⟫_ℂ = 0) : x = 0 := by
  have hsub : closure {v | IsSmoothVec σ v} ⊆ {y | ⟪y, x⟫_ℂ = 0} :=
    closure_minimal (fun v hv => h v hv) (isClosed_eq (Continuous.inner continuous_id continuous_const)
      continuous_const)
  exact inner_self_eq_zero.1 (hsub hx)
end GlobalTheory.DiffQuot
