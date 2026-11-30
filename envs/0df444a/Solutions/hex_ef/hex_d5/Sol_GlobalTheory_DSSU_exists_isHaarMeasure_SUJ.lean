-- Prove2me | solution 1 for GlobalTheory.DSSU.exists_isHaarMeasure_SUJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:22:42.761033+00:00
-- url     : https://prove2.me/submissions/98d0a82e-2b0d-446e-a7a8-a6144b86884f

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_0c.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLocGrowthA
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Theorems.hex_73.hex_c4.Thm_GlobalTheory_DSSU_isClosed_SUJ_in_UJ
import Theorems.hex_2f.hex_fe.Thm_GlobalTheory_DSSU_borelSpace_SUJ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.DSSU
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
attribute [instance] Fam.nacg Fam.ips
namespace GlobalTheory.DSSU
theorem _root_.solution (ε : Fin n → Bool) : ∃ μ : Measure (SUJ ε), μ.IsHaarMeasure := by
  haveI := borelSpace_SUJ ε
  haveI : LocallyCompactSpace (SUJ ε) := (isClosed_SUJ_in_UJ ε).isClosedEmbedding_subtypeVal.locallyCompactSpace
  exact ⟨Measure.haar, inferInstance⟩
end GlobalTheory.DSSU
