-- Prove2me | solution 1 for GlobalTheory.Cyc.Cont.ex_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:35:55.470826+00:00
-- url     : https://prove2.me/submissions/34742ea0-6021-4934-aed7-36e8efb5573e

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
import Definitions.hex_98.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDisc
import Theorems.hex_2f.hex_21.Thm_GlobalTheory_Cyc_Cont_Bd_sum
import Theorems.hex_81.hex_85.Thm_GlobalTheory_Cyc_Cont_exists_bd_uniform

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.Cont
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.Cyc.Cont
theorem _root_.solution {κ : Type} [Fintype κ] {r : ℝ} (hr : 0 < r) (f : κ → K⟦X⟧) (h : ∀ i, ∃ c, Bd r c (f i)) :
    ∃ c, Bd r c (∑ i, f i) := by
  obtain ⟨c, h0, hc⟩ := exists_bd_uniform f h
  exact ⟨c, Bd.sum _ _ hr h0 fun i _ => hc i⟩
end GlobalTheory.Cyc.Cont
