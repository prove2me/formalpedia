-- Prove2me | solution 1 for GlobalTheory.Tube.row_kap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:01:52.877743+00:00
-- url     : https://prove2.me/submissions/1c28caf7-cd23-460f-bc76-07a07a5ce603

import Mathlib
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KapMulLast
import Theorems.hex_73.hex_ec.Thm_GlobalTheory_Tube_kap_mul_last

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.Tube
variable {k : ℕ} {η : ℝ}
namespace GlobalTheory.Tube
theorem _root_.solution (A : Matrix (Fin k) (Fin k) ℂ) (u : ℂ) (g : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    row (kap A u * g) = fun j => u * row g j := funext fun _ => kap_mul_last _ _ _ _
end GlobalTheory.Tube
