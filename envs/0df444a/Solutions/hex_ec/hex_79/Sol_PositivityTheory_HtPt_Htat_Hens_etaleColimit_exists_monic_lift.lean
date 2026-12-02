-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.Hens.etaleColimit.exists_monic_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:41:38.921952+00:00
-- url     : https://prove2.me/submissions/e4611c42-7ff5-4c50-9fba-3a8d9e81a158

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA
import Theorems.hex_b1.hex_b7.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_exists_of_finset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Limits Polynomial IsLocalRing TensorProduct
universe u v w
variable (R : Type u) [CommRing R] (K : Type u) [Field K] [Algebra R K]
open PointedEtale
open PositivityTheory.HtPt.Htat.Hens.etaleColimit
variable {R K}
namespace PositivityTheory.HtPt.Htat.Hens.etaleColimit
theorem _root_.solution (F : (etaleColimit R K)[X]) (hF : F.Monic) :
    ∃ (X : PointedEtale R K) (q : X[X]), q.Monic ∧ q.map (of X) = F := by
  classical
  obtain ⟨X, hX⟩ := exists_of_finset (F.support.image F.coeff)
  have hl : F ∈ lifts (of X) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    by_cases hn : n ∈ F.support
    · exact hX _ (Finset.mem_image_of_mem _ hn)
    · rw [notMem_support_iff.1 hn]
      exact ⟨0, map_zero _⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic hl hF
  exact ⟨X, q, hqm, hq⟩
end PositivityTheory.HtPt.Htat.Hens.etaleColimit
