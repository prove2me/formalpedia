-- Prove2me | solution 1 for GlobalTheory.BK.HatInj.exists_lastMax
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:01:03.499844+00:00
-- url     : https://prove2.me/submissions/f4324667-33b0-4a76-8904-bcca100bcf5f

import Mathlib
import Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SndDualLiftAlgebraMap
import Definitions.hex_0c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLastMaxOfMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BK PowerSeries Filter Topology
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.HatInj
namespace GlobalTheory.BK.HatInj
theorem _root_.solution {w : ℕ → ℝ} (hw : Tendsto w atTop (𝓝 0)) {n₀ : ℕ} (h₀ : 0 < w n₀) :
    ∃ d, LastMax w d := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hw.eventually (gt_mem_nhds h₀))
  have hn₀ : n₀ < N := by
    by_contra hc
    exact lt_irrefl _ (hN n₀ (not_lt.mp hc))
  obtain ⟨a, ha, hmax⟩ := (Finset.range N).exists_max_image w ⟨n₀, Finset.mem_range.mpr hn₀⟩
  have hbig : ∀ n, N ≤ n → w n < w a := fun n hn =>
    (hN n hn).trans_le (hmax n₀ (Finset.mem_range.mpr hn₀))
  let T := (Finset.range N).filter (fun n => w n = w a)
  have hTne : T.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  have hda : w (T.max' hTne) = w a := (Finset.mem_filter.mp (T.max'_mem hTne)).2
  refine ⟨T.max' hTne, fun n => ?_, fun n hn => ?_⟩
  · rw [hda]
    rcases lt_or_ge n N with hnN | hnN
    · exact hmax n (Finset.mem_range.mpr hnN)
    · exact (hbig n hnN).le
  · rw [hda]
    rcases lt_or_ge n N with hnN | hnN
    · refine lt_of_le_of_ne (hmax n (Finset.mem_range.mpr hnN)) fun heq => ?_
      have hT : n ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnN, heq⟩
      exact absurd (T.le_max' n hT) (not_le.mpr hn)
    · exact hbig n hnN
end GlobalTheory.BK.HatInj
