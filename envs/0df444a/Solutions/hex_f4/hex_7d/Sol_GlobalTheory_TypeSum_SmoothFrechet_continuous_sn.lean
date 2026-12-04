-- Prove2me | solution 1 for GlobalTheory.TypeSum.SmoothFrechet.continuous_sn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:42:45.653991+00:00
-- url     : https://prove2.me/submissions/727beb60-27f5-4c3b-b2b2-20a6d7411350

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_58.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalLog
import Definitions.hex_02.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedDerivativeFamiliesModerateGrowthStatement
import Definitions.hex_ca.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorsModerateGrowthSmoothFrechetRep
import Theorems.hex_9d.hex_73.Thm_GlobalTheory_TypeSum_SmoothFrechet_sn_succ
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.SmoothFrechet
variable {n : ℕ} {ε : Fin n → Bool} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ρ : Mx n → (E →L[ℂ] E)}
variable {d : ℕ}
namespace GlobalTheory.TypeSum.SmoothFrechet
theorem _root_.solution (b : Fin d → lie (Jm ε)) (k : ℕ) : Continuous (sn ρ b k) := by
  induction k with
  | zero => exact (continuous_eval []).norm
  | succ k ih =>
    rw [show ⇑(sn ρ b (k + 1)) = _ from funext (sn_succ b k)]
    exact continuous_finset_sum _ fun j _ => ih.comp (der ρ (b j)).continuous
end GlobalTheory.TypeSum.SmoothFrechet
